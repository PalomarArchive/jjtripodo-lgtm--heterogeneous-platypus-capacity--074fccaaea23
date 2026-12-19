module
public import PlatypusAffinityLimit

@[expose] public section
namespace PlatypusMidpointCorrectionBound
open PlatypusMatrixDeficiency PlatypusAffinityDeficiency PlatypusAffinityLimit PlatypusMidpointProfile
open scoped ComplexOrder

/-- A normalized testing curve correction is bounded at both endpoints,
uniformly for finite classical curves and the true matrix curve. -/
theorem correction_bounds {t v : ℝ}
    (hd : 0 ≤ 1-v ∧ 1-v ≤ min t 1) :
    0 ≤ v - max (1-t) 0 ∧ v - max (1-t) 0 ≤ min t 1 := by
  have h0 : 0 ≤ v := by linarith [hd.2.trans (min_le_right t 1)]
  have h1 : v ≤ 1 := by linarith [hd.1]
  have h2 : 1-t ≤ v := by linarith [hd.2.trans (min_le_left t 1)]
  refine ⟨sub_nonneg.mpr (max_le h2 h0), le_min ?_ ?_⟩
  · linarith [le_max_left (1-t) (0:ℝ)]
  · linarith [le_max_right (1-t) (0:ℝ)]

theorem matrix_correction_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    let v := profile hA.isHermitian hB.isHermitian t
    0 ≤ v - max (1-t) 0 ∧ v - max (1-t) 0 ≤ min t 1 :=
  correction_bounds (matrix_deficiency_bounds hA hB ha hb ht)

theorem normalized_midpoint_weight_le_affinity_weight {t : ℝ} (ht : 0 < t) :
    1/(t*(1+t)^2) ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hx : Real.sqrt t ≤ (1+t)^2 := by
    nlinarith [sq_nonneg t]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx ht.le)
      (Real.rpow_nonneg ht.le _)

#print axioms matrix_correction_bounds
#print axioms normalized_midpoint_weight_le_affinity_weight
end PlatypusMidpointCorrectionBound
