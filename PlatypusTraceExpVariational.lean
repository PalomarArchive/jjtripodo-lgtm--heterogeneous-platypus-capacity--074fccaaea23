module
public import PlatypusLogEuclideanBound

@[expose] public section
namespace PlatypusTraceExpVariational
open Set MeasureTheory Matrix
open PlatypusMatrixLogWeights PlatypusSpectralComposition PlatypusDiagonalFunctional
open PlatypusFrenkelEntropy PlatypusFrenkelMidpoint PlatypusHockeyTriangle PlatypusGeneralHockey
open PlatypusSpectralEffects PlatypusMidpointTail PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def matExp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :=
  spectralMatrix hH Real.exp

noncomputable def matEntropy {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :=
  -(A*spectralMatrix hA Real.log).trace.re

theorem matExp_pd {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (matExp hH).PosDef := by
  unfold matExp
  rw [form_eq,← Matrix.star_eq_conjTranspose,
    (Unitary.isUnit_coe (U := hH.eigenvectorUnitary)).posDef_star_right_conjugate_iff]
  exact Matrix.posDef_diagonal_iff.mpr (fun x => Complex.zero_lt_real.mpr (Real.exp_pos _))

theorem matExp_log {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    spectralMatrix (matExp_pd hH).isHermitian Real.log = H := by
  have h := spectral_comp hH Real.exp Real.log (matExp_pd hH).isHermitian
  rw [show Real.log ∘ Real.exp = id by funext x; exact Real.log_exp x,spectralMatrix_id] at h
  exact h

theorem relEntropy_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    0 ≤ relEntropy hA.isHermitian hB.isHermitian := by
  have hh := hockeyC_forward hA hB.posSemidef
    (fun i hi => ((hB.eigenvalues_pos i).ne' hi).elim)
  rw [← hh.2]
  apply integral_nonneg_of_ae
  exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
    have ht' : 0 < t := ht
    exact div_nonneg (hockeyC_nonneg _ _ _) ht'.le)

theorem exp_variational_upper {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosSemidef) :
    (A*H).trace.re+matEntropy hA.isHermitian+A.trace.re ≤ (matExp hH).trace.re := by
  have h := relEntropy_nonneg hA (matExp_pd hH)
  unfold relEntropy entropyDifference at h
  rw [matExp_log] at h
  unfold matEntropy
  linarith

theorem exp_variational_attain {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    let A := matExp hH
    (A*H).trace.re+matEntropy (matExp_pd hH).isHermitian+A.trace.re = (matExp hH).trace.re := by
  dsimp only
  unfold matEntropy
  rw [matExp_log]
  ring

theorem midpoint_exp_convex {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian) :
    (matExp (smul_hermitian (hH.add hK) (1/2))).trace.re ≤
      ((matExp hH).trace.re+(matExp hK).trace.re)/2 := by
  let M := midpoint H K
  let hM : M.IsHermitian := smul_hermitian (hH.add hK) (1/2)
  let A := matExp hM
  let hA := (matExp_pd hM).posSemidef
  have ha := exp_variational_attain hM
  change (A*M).trace.re+matEntropy hA.isHermitian+A.trace.re = A.trace.re at ha
  have h1 := exp_variational_upper hH hA
  have h2 := exp_variational_upper hK hA
  have h3 : (A*M).trace.re = ((A*H).trace.re+(A*K).trace.re)/2 := by
    dsimp only [M]
    rw [Matrix.trace_mul_comm A, ← pairing_trace, pairing_midpoint,
      pairing_trace,pairing_trace,Matrix.trace_mul_comm H,Matrix.trace_mul_comm K]
  rw [h3] at ha
  change A.trace.re ≤ _
  linarith

theorem js_is_entropy_difference {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let M := midpoint A B
    let hM := (midpoint_psd hA hB).isHermitian
    (entropyDifference A M hA.isHermitian hM + entropyDifference B M hB.isHermitian hM)/2 =
      matEntropy hM - (matEntropy hA.isHermitian + matEntropy hB.isHermitian)/2 := by
  dsimp only
  unfold matEntropy entropyDifference
  let L := spectralMatrix (midpoint_psd hA hB).isHermitian Real.log
  have h : (midpoint A B * L).trace.re = ((A*L).trace.re+(B*L).trace.re)/2 := by
    rw [← pairing_trace,pairing_midpoint,pairing_trace,pairing_trace]
  change ((A * spectralMatrix hA.isHermitian Real.log).trace.re - (A*L).trace.re +
    ((B * spectralMatrix hB.isHermitian Real.log).trace.re - (B*L).trace.re))/2 =
      -(midpoint A B * L).trace.re -
        (-(A * spectralMatrix hA.isHermitian Real.log).trace.re +
          -(B * spectralMatrix hB.isHermitian Real.log).trace.re)/2
  rw [h]
  ring

#print axioms exp_variational_upper
#print axioms midpoint_exp_convex
#print axioms js_is_entropy_difference
end PlatypusTraceExpVariational
