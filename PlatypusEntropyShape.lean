module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PlatypusEntropyShape
open Set

noncomputable def logOdds (u : ℝ) : ℝ := Real.log (1+u) - Real.log (1-u)

theorem odds_deriv {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt logOdds (2 / (1-u^2)) u := by
  have h₁ : (1:ℝ) + u ≠ 0 := by linarith [hu.1]
  have h₂ : (1:ℝ) - u ≠ 0 := by linarith [hu.2]
  have h₁' : HasDerivAt (fun z : ℝ => 1 + z) 1 u := by
    simpa using (hasDerivAt_id u).const_add (1:ℝ)
  have h₂' : HasDerivAt (fun z : ℝ => 1 - z) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub (1:ℝ)
  convert (h₁'.log h₁).sub (h₂'.log h₂) using 1
  · rfl
  have hn : (1:ℝ) - u^2 ≠ 0 := by
    have h : (1:ℝ)-u^2 = (1+u)*(1-u) := by ring
    rw [h]
    exact mul_ne_zero h₁ h₂
  field_simp
  ring

/-- Exactly the sign needed for the second derivative in the entropy budget. -/
theorem odds_ge_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    2 * u ≤ logOdds u := by
  let F : ℝ → ℝ := fun x => logOdds x - 2*x
  have hD : ∀ x ∈ Icc 0 u, HasDerivAt F (2 / (1-x^2) - 2) x := by
    intro x hx
    have h : x ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 h1⟩
    convert (odds_deriv h).sub ((hasDerivAt_id x).const_mul (2:ℝ)) using 1
    · rfl
    · ring
  have hm : MonotoneOn F (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun x hx => (hD x hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x hx => (hD x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxu : x ∈ Icc 0 u := interior_subset hx
      have hxx : x < 1 := hxu.2.trans_lt h1
      have hp : 0 < 1 - x^2 := by
        have h₁x : 0 < (1:ℝ)+x := by linarith [hxu.1]
        have h₂x : 0 < (1:ℝ)-x := by linarith
        nlinarith [mul_pos h₁x h₂x]
      rw [(hD x hxu).deriv, sub_nonneg, le_div_iff₀ hp]
      nlinarith [sq_nonneg x]
  have hb := hm (show 0 ∈ Icc 0 u from ⟨le_rfl,h0⟩) (show u ∈ Icc 0 u from ⟨h0,le_rfl⟩) h0
  have hz : F 0 = 0 := by simp [F, logOdds]
  rw [hz] at hb
  exact sub_nonneg.mp hb

#print axioms odds_deriv
#print axioms odds_ge_two_mul

noncomputable def rad (x : ℝ) : ℝ := Real.sqrt (1-4*x^2)
noncomputable def cost (x : ℝ) : ℝ := Real.binEntropy ((1-rad x)/2)
noncomputable def slope (x : ℝ) : ℝ := 2 * x * logOdds (rad x) / rad x

theorem rad_data {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    0 < rad x ∧ rad x < 1 ∧ rad x ^ 2 = 1-4*x^2 := by
  have hp : 0 < 1-4*x^2 := by nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  have hs := Real.sq_sqrt hp.le
  have h0 : 0 < rad x := Real.sqrt_pos.2 hp
  have h1 : rad x < 1 := by
    change (Real.sqrt (1-4*x^2)) < 1
    nlinarith [mul_self_pos.mpr hx.1.ne', Real.sqrt_nonneg (1-4*x^2)]
  exact ⟨h0, h1, hs⟩

theorem rad_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt rad (-4*x/rad x) x := by
  obtain ⟨h, _, hh⟩ := rad_data hx
  have hne : (1-4*x^2) ≠ 0 := by rw [← hh]; exact pow_ne_zero 2 h.ne'
  have hu : HasDerivAt (fun z : ℝ => 1-4*z^2) (-8*x) x := by
    convert (((hasDerivAt_id x).pow 2).const_mul (4:ℝ)).const_sub (1:ℝ) using 1
    · funext y
      rfl
    · simp only [id_eq]
      ring
  convert hu.sqrt hne using 1
  · rfl
  · change -4 * x / rad x = -8 * x / (2 * rad x)
    field_simp
    ring

theorem cost_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt cost (slope x) x := by
  obtain ⟨h0, h1, _⟩ := rad_data hx
  have p0 : (1-rad x)/2 ≠ 0 := by linarith
  have p1 : (1-rad x)/2 ≠ 1 := by linarith
  have hp : HasDerivAt (fun x => (1-rad x)/2) (2 * x / rad x) x := by
    convert ((rad_deriv hx).const_sub (1:ℝ)).div_const (2:ℝ) using 1
    ring
  convert (Real.hasDerivAt_binEntropy p0 p1).comp x hp using 1
  · rfl
  · unfold slope logOdds
    have h₁ : (1+rad x) ≠ 0 := by linarith
    have h₂ : (1-rad x) ≠ 0 := by linarith
    rw [show (1:ℝ)-(1-rad x)/2 = (1+rad x)/2 by ring, Real.log_div h₁ (by norm_num), Real.log_div h₂ (by norm_num)]
    ring

theorem slope_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1/2)) :
    HasDerivAt slope (2 * (logOdds (rad x) - 2 * rad x) / (rad x)^3) x := by
  obtain ⟨h0, h1, hh⟩ := rad_data hx
  have hOdds := (odds_deriv (show rad x ∈ Ioo (-1:ℝ) 1 from ⟨by linarith,h1⟩)).comp x (rad_deriv hx)
  have hLin : HasDerivAt (fun x : ℝ => 2*x) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2:ℝ)
  convert (hLin.mul hOdds).div (rad_deriv hx) h0.ne' using 1
  · rfl
  · simp only [Function.comp_apply, Pi.mul_apply]
    have hD : 1 - (rad x)^2 = 4*x^2 := by linarith
    rw [hD]
    field_simp [h0.ne', hx.1.ne']
    ring_nf
    linear_combination -logOdds (rad x) * hh

theorem cost_convex : ConvexOn ℝ (Icc (0 : ℝ) (1/2)) cost := by
  have hcont : Continuous cost :=
    Real.binEntropy_continuous.comp (by unfold rad; fun_prop)
  apply convexOn_of_deriv2_nonneg (convex_Icc ..) hcont.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (cost_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    apply DifferentiableOn.congr (fun x hx => (slope_deriv hx).differentiableAt.differentiableWithinAt)
    exact fun x hx => (cost_deriv hx).deriv
  · rw [interior_Icc]
    intro x hx
    rw [Function.iterate_succ_apply', Function.iterate_one]
    have eq : deriv cost =ᶠ[nhds x] slope :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (cost_deriv hy).deriv
    rw [eq.deriv_eq, (slope_deriv hx).deriv]
    obtain ⟨h0,h1,_⟩ := rad_data hx
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (odds_ge_two_mul h0.le h1))) (by positivity)

theorem cost_monotone : MonotoneOn cost (Icc (0:ℝ) (1/2)) := by
  have hcont : Continuous cost :=
    Real.binEntropy_continuous.comp (by unfold rad; fun_prop)
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hcont.continuousOn
  · rw [interior_Icc]
    exact fun x hx => (cost_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    rw [(cost_deriv hx).deriv]
    obtain ⟨h0,h1,_⟩ := rad_data hx
    have hl := (show 0 ≤ 2 * rad x by positivity).trans (odds_ge_two_mul h0.le h1)
    unfold slope
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hx.1.le) hl) h0.le

#print axioms cost_monotone
#print axioms cost_deriv
#print axioms slope_deriv
#print axioms cost_convex
end PlatypusEntropyShape
