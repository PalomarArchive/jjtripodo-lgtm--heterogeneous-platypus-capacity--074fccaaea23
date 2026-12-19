module
public import PlatypusAffinityDeficiency

@[expose] public section
namespace PlatypusMatrixDeficiency
open PlatypusMidpointProfile PlatypusSampledGrid PlatypusProfileSlopes
open PlatypusInertiaHermitian PlatypusHockeyScaling PlatypusHermitianTesting
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_nonneg {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : 0 ≤ profile hA hB t := by
  unfold profile positiveTrace PlatypusTestingCurve.posTrace
  exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem matrix_deficiency_bounds {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) {t : ℝ} (ht : 0 ≤ t) :
    let d := 1 - profile hA.isHermitian hB.isHermitian t
    0 ≤ d ∧ d ≤ min t 1 := by
  dsimp only
  have h := profile_secant hA.isHermitian hB hb ht
  dsimp only at h
  rw [profile_zero hA hB.isHermitian ha, sub_zero] at h
  exact ⟨by linarith [h.2],le_min (by linarith [h.1]) (by linarith [profile_nonneg hA.isHermitian hB.isHermitian t])⟩

/-- The upper bound for the affinity kernel separates into two integrable
powers, with the apparent singularity reduced by one power at zero. -/
theorem affinity_majorant {t : ℝ} (ht : 0 < t) :
    min t 1 * t ^ (-(3/2):ℝ) =
      if t ≤ 1 then t ^ (-(1/2):ℝ) else t ^ (-(3/2):ℝ) := by
  split_ifs with h
  · rw [min_eq_left h]
    conv_lhs => lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht]
    norm_num
  · rw [min_eq_right (le_of_not_ge h),one_mul]

#print axioms profile_nonneg
#print axioms matrix_deficiency_bounds
#print axioms affinity_majorant
end PlatypusMatrixDeficiency
