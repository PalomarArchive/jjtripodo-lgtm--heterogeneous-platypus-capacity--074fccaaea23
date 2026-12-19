module
public import PlatypusSpectralComposition

@[expose] public section
namespace PlatypusLogEuclideanBound
open Set MeasureTheory Matrix
open PlatypusMatrixLogWeights PlatypusSpectralComposition
open PlatypusEntropyShape PlatypusFrenkelMidpoint PlatypusFrenkelEntropy
open PlatypusHockeyTriangle PlatypusOverlapDefect PlatypusTestingEntropyBound
open PlatypusTestingEntropyBound PlatypusOverlapBridge PlatypusAffinityLimit PlatypusMidpointProfile
open PlatypusSpectralEffects PlatypusMidpointTail PlatypusGeneralHockey
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def logMid {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :=
  midpoint (spectralMatrix hA Real.log) (spectralMatrix hB Real.log)

theorem logMid_hermitian {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (logMid hA hB).IsHermitian :=
  PlatypusInertiaResolvent.smul_hermitian
    ((form_hermitian hA Real.log).add (form_hermitian hB Real.log)) (1/2)

noncomputable def expMid {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :=
  spectralMatrix (logMid_hermitian hA hB) Real.exp

theorem expMid_psd {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (expMid hA hB).PosSemidef :=
  form_positive _ _ (fun x => (Real.exp_pos x).le)

theorem expMid_log {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    spectralMatrix (expMid_psd hA hB).isHermitian Real.log = logMid hA hB := by
  have h := spectral_comp (logMid_hermitian hA hB) Real.exp Real.log
    (expMid_psd hA hB).isHermitian
  have h₂ : Real.log ∘ Real.exp = id := by funext x; exact Real.log_exp x
  rw [h₂,spectralMatrix_id] at h
  exact h

theorem expMid_cancellation {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let T := expMid hA hB
    let hT := (expMid_psd hA hB).isHermitian
    (relEntropy hT hA+relEntropy hT hB)/2 = 1 - T.trace.re := by
  dsimp only
  unfold relEntropy entropyDifference
  rw [expMid_log]
  have he : ((expMid hA hB) * logMid hA hB).trace.re =
      (((expMid hA hB)*spectralMatrix hA Real.log).trace.re +
        ((expMid hA hB)*spectralMatrix hB Real.log).trace.re)/2 := by
    rw [Matrix.trace_mul_comm (expMid hA hB), ← pairing_trace, logMid, pairing_midpoint,
      pairing_trace,pairing_trace,Matrix.trace_mul_comm (spectralMatrix hA Real.log),
      Matrix.trace_mul_comm (spectralMatrix hB Real.log)]
  rw [he,ha,hb]
  norm_num
  ring

theorem testing_affinity_ge_expMid {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (ha : A.trace = 1) (hb : B.trace = 1) :
    (expMid hA.isHermitian hB.isHermitian).trace.re ≤
      (∫ t in Ioi (0:ℝ), densityKernel (profile hA.isHermitian hB.isHermitian) t)/4 := by
  have h := testing_defect_le_entropies hA.posSemidef
    (expMid_psd hA.isHermitian hB.isHermitian) hB.posSemidef ha hb
    (fun i hi => ((hA.eigenvalues_pos i).ne' hi).elim)
    (fun i hi => ((hB.eigenvalues_pos i).ne' hi).elim)
  rw [expMid_cancellation hA.isHermitian hB.isHermitian ha hb] at h
  linarith

theorem logEuclidean_entropy_bound {A B : Matrix ι ι ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let hM := (midpoint_psd hA.posSemidef hB.posSemidef).isHermitian
    (entropyDifference A (midpoint A B) hA.isHermitian hM +
      entropyDifference B (midpoint A B) hB.isHermitian hM)/2 +
      cost ((expMid hA.isHermitian hB.isHermitian).trace.re/2) ≤ Real.log 2 := by
  dsimp only
  let v := (expMid hA.isHermitian hB.isHermitian).trace.re
  let f := profile hA.isHermitian hB.isHermitian
  let b := (∫ t in Ioi (0:ℝ), densityKernel f t)/4
  have hvb : v ≤ b := testing_affinity_ge_expMid hA hB ha hb
  have hv0 : 0 ≤ v := by
    dsimp only [v]
    rw [← PlatypusHockeyScaling.positiveTrace_psd (expMid_psd hA.isHermitian hB.isHermitian)]
    exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
  have hb1 : b ≤ 1 := by
    have hn : 0 ≤ ∫ t in Ioi (0:ℝ),
        hockeyC hA.isHermitian hB.isHermitian t*t^(-(3/2):ℝ) := by
      apply integral_nonneg_of_ae
      exact (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
        have ht' : 0 < t := ht
        exact mul_nonneg (hockeyC_nonneg _ _ _) (Real.rpow_nonneg ht'.le _))
    rw [(testing_defect_identity hA.posSemidef hB.posSemidef ha hb).2] at hn
    dsimp [b,f]
    linarith
  have hmono := cost_monotone
    (show v/2 ∈ Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    (show b/2 ∈ Icc (0:ℝ) (1/2) from ⟨by linarith,by linarith⟩)
    (by linarith : v/2 ≤ b/2)
  have h := matrix_js_testing_bound hA.posSemidef hB.posSemidef ha hb
  dsimp [v,b,f] at hmono
  linarith

#print axioms testing_affinity_ge_expMid
#print axioms logEuclidean_entropy_bound
end PlatypusLogEuclideanBound
