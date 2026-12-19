module
public import PlatypusClockDifferential

@[expose] public section
namespace PlatypusClockLimits
open Filter Set
open scoped Topology
open PlatypusScalarClock PlatypusClockDifferential PlatypusOptimizerSpectrum

theorem phi_gt_one : 1 < phi := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_nonneg (5:ℝ)
  unfold phi
  nlinarith

theorem phi_quad : phi^2 = phi + 1 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold phi
  nlinarith

theorem phi_u : u (Real.log phi) = 1/phi^2 := by
  unfold u
  rw [show -2*Real.log phi = -(Real.log phi + Real.log phi) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_log phi_pos, one_div,pow_two]

theorem phi_zz : zz (Real.log phi) = phi/(phi+2) := by
  unfold zz
  rw [phi_u]
  have hp : (1:ℝ)+1/phi^2 ≠ 0 := by positivity
  have hq : phi+2 ≠ 0 := ne_of_gt (by linarith [phi_pos])
  field_simp [hp,hq,phi_pos.ne']
  nlinarith [phi_quad]

theorem clock_at_zero (a : ℝ) (ha : 0 < a) :
    L a 0 = Real.exp a * (1+u a) ∧ D a 0 = L a 0 ∧ W a 0 = 0 := by
  have hy : Y a 0=a := by simp [Y]
  have hu : 0 < 1+u a := by linarith [u_pos a]
  have hz := (clock_geometry ha).2.1
  have hL : L a 0 = Real.exp a * (1+u a) := by
    unfold L
    rw [hy,sub_zero, one_mul, Real.exp_add,Real.exp_log hu]
  have hD : D a 0 = L a 0 := by
    unfold D
    rw [hy, mul_div_cancel_right₀ _ hz.ne']
  exact ⟨hL,hD,by unfold W; rw [hD,sub_self]⟩

theorem clock_at_zero_phi : D (Real.log phi) 0 = (phi+2)/phi := by
  have ha := Real.log_pos phi_gt_one
  obtain ⟨hL,hD,_⟩ := clock_at_zero _ ha
  rw [hD,hL,Real.exp_log phi_pos,phi_u]
  field_simp [phi_pos.ne']
  nlinarith [phi_quad]

theorem uY_right_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => u (Y a t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => (1-t)/(1-t+2*a)) 1 := by
    apply ContinuousAt.div <;> first | fun_prop | simp [ha.ne']
  have hlim := hc.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hlim' : Tendsto (fun t : ℝ => (1-t)/(1-t+2*a)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
  · exact Filter.Eventually.of_forall (fun t => (u_pos _).le)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < 1-t := sub_pos.mpr ht
    have hs : 0 < 1-t+2*a := by linarith
    have hy : 0 < Y a t := div_pos ha hp
    have he := Real.add_one_le_exp (2*Y a t)
    have hp2 : 0 < 1 + 2*Y a t := by linarith
    unfold u
    rw [show -2*Y a t = -(2*Y a t) by ring, Real.exp_neg]
    have hh : (Real.exp (2*Y a t))⁻¹ ≤ (1+2*Y a t)⁻¹ := by
      apply inv_anti₀ hp2
      linarith
    convert hh using 1
    unfold Y
    field_simp [hp.ne']

theorem clock_right_limits {a : ℝ} (ha : 0 < a) :
    Tendsto (D a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp a / zz a)) ∧
    Tendsto (W a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp a / zz a - Real.exp a)) := by
  have hu := uY_right_limit ha
  have hu1 : Tendsto (fun t => 1+u (Y a t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hu
  have hu2 : Tendsto (fun t => 1-u (Y a t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hu
  have hz : Tendsto (fun t => zz (Y a t)) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    unfold zz
    have h := hu2.div hu1 one_ne_zero
    change Tendsto (fun t => (1-u (Y a t))/(1+u (Y a t))) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)/1)) at h
    simpa using h
  have hr : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝 0) := by
    have hh : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
    simpa using hh.tendsto.mono_left
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hlog : Tendsto (fun t => Real.log (1+u (Y a t))) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hu1
  have hL : Tendsto (L a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp a)) := by
    unfold L
    have hx : Tendsto (fun t => a+(1-t)*Real.log (1+u (Y a t))) (𝓝[<] (1:ℝ)) (𝓝 a) := by
      simpa using tendsto_const_nhds.add (hr.mul hlog)
    exact Real.continuous_exp.continuousAt.tendsto.comp hx
  have hD : Tendsto (D a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp a / zz a)) := by
    unfold D
    simpa using (hL.mul hz).div_const (zz a)
  exact ⟨hD,hD.sub hL⟩

theorem clock_phi_right :
    Tendsto (D (Real.log phi)) (𝓝[<] (1:ℝ)) (𝓝 (phi+2)) ∧
      Tendsto (W (Real.log phi)) (𝓝[<] (1:ℝ)) (𝓝 2) := by
  have h := clock_right_limits (Real.log_pos phi_gt_one)
  rw [Real.exp_log phi_pos,phi_zz,div_div_eq_mul_div,
    mul_div_cancel_left₀ _ phi_pos.ne', add_sub_cancel_left] at h
  exact h

#print axioms clock_at_zero_phi
#print axioms clock_phi_right
end PlatypusClockLimits
