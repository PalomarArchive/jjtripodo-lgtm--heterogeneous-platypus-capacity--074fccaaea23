module
public import PlatypusUnitaryEntropy

@[expose] public section
namespace PlatypusBinaryPinchBound
open Matrix Set
open PlatypusTraceExpVariational PlatypusUnitaryEntropy PlatypusSpectralComposition
open PlatypusLogEuclideanBound PlatypusFrenkelMidpoint PlatypusEntropyShape
open PlatypusInertiaResolvent PlatypusFrenkelEntropy
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pinched_entropy_cost {A U : Matrix ι ι ℂ} (hA : A.PosDef)
    (hB : (U*A*Uᴴ).PosDef) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) (ha : A.trace = 1) :
    let hM := (midpoint_psd hA.posSemidef hB.posSemidef).isHermitian
    matEntropy hM - matEntropy hA.isHermitian +
      cost ((expMid hA.isHermitian hB.isHermitian).trace.re/2) ≤ Real.log 2 := by
  dsimp only
  have hb : (U*A*Uᴴ).trace = 1 := (trace_conjugation A U hu).trans ha
  have h := logEuclidean_entropy_bound hA hB ha hb
  dsimp only at h
  have he := js_is_entropy_difference hA.posSemidef hB.posSemidef
  dsimp only at he
  rw [he,entropy_unitary hA.isHermitian hB.isHermitian hu hu'] at h
  linarith

theorem matEntropy_midpoint_concave {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let hM := (midpoint_psd hA hB).isHermitian
    (matEntropy hA.isHermitian+matEntropy hB.isHermitian)/2 ≤ matEntropy hM := by
  dsimp only
  have hm : (midpoint A B).trace = 1 := by
    rw [PlatypusFrenkelMidpoint.midpoint,Matrix.trace_smul,Matrix.trace_add,ha,hb]
    norm_num
  have hC1 := PlatypusGeneralHockey.hockeyC_integral hA (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).1)
  have hC2 := PlatypusGeneralHockey.hockeyC_integral hB (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).2)
  have hn (X : Matrix ι ι ℂ) (hp : X.PosSemidef) :
      0 ≤ ∫ t in Ioi (0:ℝ),
        PlatypusGeneralHockey.hockeyC hp.isHermitian (midpoint_psd hA hB).isHermitian t/t := by
    apply MeasureTheory.integral_nonneg_of_ae
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
      have ht' : 0 < t := ht
      exact div_nonneg (PlatypusHockeyTriangle.hockeyC_nonneg _ _ _) ht'.le)
  have hna := hn A hA
  have hnb := hn B hB
  rw [hC1.2,ha,hm] at hna
  rw [hC2.2,hb,hm] at hnb
  have h := js_is_entropy_difference hA hB
  dsimp only at h
  norm_num at hna hnb
  linarith

#print axioms pinched_entropy_cost
#print axioms matEntropy_midpoint_concave
end PlatypusBinaryPinchBound
