module
public import PlatypusSectorThermal
public import PlatypusEndpointEnvelope

@[expose] public section
namespace PlatypusScalarClock
open PlatypusEntropyShape Set

noncomputable def u (y : ℝ) := Real.exp (-2*y)
noncomputable def ĝ (y : ℝ) := Real.exp (-y)/(1+u y)
noncomputable def zz (y : ℝ) := (1-u y)/(1+u y)

theorem u_pos (y : ℝ) : 0 < u y := Real.exp_pos _
theorem u_lt_one {y : ℝ} (hy : 0 < y) : u y < 1 := by
  unfold u
  rw [← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (by linarith)

theorem uu (y : ℝ) : (Real.exp (-y))^2 = u y := by
  rw [pow_two,← Real.exp_add]
  unfold u
  congr 1
  ring

theorem clock_geometry {y : ℝ} (hy : 0 < y) :
    ĝ y ∈ Ioo (0:ℝ) (1/2) ∧ 0 < zz y ∧ zz y < 1 ∧
      rad (ĝ y) = zz y ∧ 1 - (zz y)^2 = 4*(ĝ y)^2 := by
  have hu := u_pos y
  have hu1 := u_lt_one hy
  have hp : 0 < 1 + u y := by linarith
  have hz0 : 0 < zz y := div_pos (sub_pos.mpr hu1) hp
  have hz1 : zz y < 1 := (div_lt_one hp).mpr (by linarith)
  have eq : 1-(zz y)^2 = 4*(ĝ y)^2 := by
    unfold zz ĝ
    field_simp [hp.ne']
    rw [uu]
    ring
  have hg0 : 0 < ĝ y := div_pos (Real.exp_pos _) hp
  have hg1 : ĝ y < 1/2 := by
    by_contra! hn
    nlinarith [sq_pos_of_pos hz0, sq_nonneg (ĝ y - 1/2)]
  have hr : rad (ĝ y) = zz y := by
    unfold rad
    rw [show 1-4*(ĝ y)^2 = (zz y)^2 by linarith]
    exact Real.sqrt_sq hz0.le
  exact ⟨⟨hg0,hg1⟩,hz0,hz1,hr,eq⟩

theorem clock_cost {y : ℝ} (hy : 0 < y) :
    cost (ĝ y) = Real.log (1+u y) + 2*y*u y/(1+u y) := by
  obtain ⟨_, _, _, hrad, _⟩ := clock_geometry hy
  have hu := u_pos y
  have hp : 0 < 1 + u y := by linarith
  have h1 : (1 - zz y)/2 = u y/(1+u y) := by unfold zz; field_simp; ring
  have h2 : 1-u y/(1+u y) = 1/(1+u y) := by field_simp; ring
  have hlu : Real.log (u y) = -2*y := Real.log_exp _
  unfold cost
  rw [hrad,h1]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [h2, Real.negMulLog_def]
  dsimp only
  rw [
    Real.log_div hu.ne' hp.ne', Real.log_div one_ne_zero hp.ne', Real.log_one, hlu]
  field_simp
  ring

theorem clock_slope {y : ℝ} (hy : 0 < y) :
    PlatypusEntropyShape.slope (ĝ y) = 4*(ĝ y)*y / zz y := by
  obtain ⟨_, _, _, hrad, _⟩ := clock_geometry hy
  have hu := u_pos y
  have hp : 0 < 1 + u y := by linarith
  have h1 : 1 + zz y = 2/(1+u y) := by unfold zz; field_simp; ring
  have h2 : 1 - zz y = 2*u y/(1+u y) := by unfold zz; field_simp; ring
  have hlu : Real.log (u y) = -2*y := Real.log_exp _
  unfold PlatypusEntropyShape.slope logOdds
  rw [hrad, h1, h2, Real.log_div (by norm_num) hp.ne',
    Real.log_div (mul_ne_zero (by norm_num) hu.ne') hp.ne',
    Real.log_mul (by norm_num) hu.ne', hlu]
  ring

#print axioms clock_geometry
#print axioms clock_cost
#print axioms clock_slope
end PlatypusScalarClock
