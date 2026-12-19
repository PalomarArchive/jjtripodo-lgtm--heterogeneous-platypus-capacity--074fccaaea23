module
public import PlatypusEntropyShape
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
namespace PlatypusPowerTangent
open Set
open PlatypusEntropyShape

theorem rpow_upper_tangent {x g r : ℝ} (hx : 0 ≤ x) (hg : 0 < g)
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    x ^ r ≤ g ^ r + (r * g ^ (r - 1)) * (x - g) := by
  have hs : -1 ≤ x / g - 1 := by linarith [div_nonneg hx hg.le]
  have hh := rpow_one_add_le_one_add_mul_self hs hr hr'
  rw [show 1 + (x / g - 1) = x / g by ring,
    Real.div_rpow hx hg.le] at hh
  have hp : 0 < g ^ r := Real.rpow_pos_of_pos hg _
  have h := (div_le_iff₀ hp).mp hh
  rw [Real.rpow_sub_one hg.ne']
  convert h using 1
  rw [show 1 + r * (x / g - 1) = 1 + r * ((x - g) / g) by field_simp [hg.ne']]
  ring

theorem cost_lower_tangent {x g : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2))
    (hg : g ∈ Ioo (0 : ℝ) (1/2)) :
    cost g + PlatypusEntropyShape.slope g * (x - g) ≤ cost x := by
  have hg' : g ∈ Icc (0 : ℝ) (1/2) := ⟨hg.1.le,hg.2.le⟩
  rcases lt_trichotomy x g with hxg | he | hgx
  · have h := cost_convex.slope_le_deriv hx hg' hxg (cost_deriv hg).differentiableAt
    rw [(cost_deriv hg).deriv, slope_def_field] at h
    have h' := (div_le_iff₀ (sub_pos.mpr hxg)).mp h
    linarith
  · subst x
    simp
  · have h := cost_convex.deriv_le_slope hg' hx hgx (cost_deriv hg).differentiableAt
    rw [(cost_deriv hg).deriv, slope_def_field] at h
    have h' := (le_div_iff₀ (sub_pos.mpr hgx)).mp h
    linarith

theorem cost_slope_nonneg {g : ℝ} (hg : g ∈ Ioo (0 : ℝ) (1/2)) :
    0 ≤ PlatypusEntropyShape.slope g := by
  obtain ⟨h0,h1,_⟩ := rad_data hg
  have hl := (show 0 ≤ 2 * rad g by positivity).trans (odds_ge_two_mul h0.le h1)
  unfold PlatypusEntropyShape.slope
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hg.1.le) hl) h0.le

theorem scalar_composed_tangent {x g r : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2))
    (hg : g ∈ Ioo (0 : ℝ) (1/2)) (hr : 0 < r) (hr' : r ≤ 1) :
    let K := PlatypusEntropyShape.slope g / (r * g ^ (r - 1))
    K * x ^ r - cost x ≤ K * g ^ r - cost g := by
  let a := r * g ^ (r - 1)
  have ha : 0 < a := mul_pos hr (Real.rpow_pos_of_pos hg.1 _)
  let K := PlatypusEntropyShape.slope g / a
  change K * x ^ r - cost x ≤ K * g ^ r - cost g
  have hK : 0 ≤ K := div_nonneg (cost_slope_nonneg hg) ha.le
  have hac : K * a = PlatypusEntropyShape.slope g :=
    div_mul_cancel₀ _ ha.ne'
  have hu := mul_le_mul_of_nonneg_left (rpow_upper_tangent hx.1 hg.1 hr.le hr') hK
  change K * x ^ r ≤ K * (g ^ r + a * (x - g)) at hu
  rw [mul_add, ← mul_assoc K a, hac] at hu
  linarith [cost_lower_tangent hx hg]

#print axioms scalar_composed_tangent
end PlatypusPowerTangent
