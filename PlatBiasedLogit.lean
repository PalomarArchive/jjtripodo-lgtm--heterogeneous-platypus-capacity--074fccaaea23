module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

namespace HeterogeneousPlatypus

/-- Scalar inequality controlling the sign of the biased inverse-entropy second derivative. -/
theorem biased_logit_bound {p x : ℝ}
    (hp : 1 / 2 ≤ p) (hpx : p ≤ x) (hx : x < 1) :
    x - p ≤ p * (1 - p) * Real.log (x / (1 - x)) := by
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := hp0.trans_le hpx
  have hp1 : 0 < 1 - p := by linarith
  have hx1 : 0 < 1 - x := by linarith
  let f : ℝ → ℝ := fun t => p * (1-p) * (Real.log t - Real.log (1-t)) - (t-p)
  let f' : ℝ → ℝ := fun t => p*(1-p)*(t⁻¹ + (1-t)⁻¹)-1
  have hder {z : ℝ} (hz0 : 0 < z) (hz1 : 0 < 1-z) : HasDerivAt f (f' z) z := by
    have hlog : HasDerivAt Real.log z⁻¹ z := Real.hasDerivAt_log hz0.ne'
    have hflip : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
    have hflog := (Real.hasDerivAt_log hz1.ne').comp z hflip
    convert ((hlog.sub hflog).const_mul (p*(1-p))).sub ((hasDerivAt_id z).sub_const p) using 1
    · rfl
    · unfold f'; ring
  have hcont : ContinuousOn f (Set.Icc p x) := by
    intro z hz
    exact (hder (hp0.trans_le hz.1) (by linarith [hz.2])).continuousAt.continuousWithinAt
  have hmon : MonotoneOn f (Set.Icc p x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p x) hcont (f' := f')
    · intro z hz
      rw [interior_Icc] at hz
      exact (hder (hp0.trans hz.1) (by linarith [hz.2])).hasDerivWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      have hz0 : 0 < z := hp0.trans hz.1
      have hz1 : 0 < 1-z := by linarith [hz.2]
      have hquad : z*(1-z) ≤ p*(1-p) := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz.1.le) (show 1-(z+p) ≤ 0 by linarith [hz.1])]
      have hsum : z⁻¹+(1-z)⁻¹ = 1 / (z*(1-z)) := by
        field_simp [hz0.ne', hz1.ne']; ring
      change 0 ≤ p*(1-p)*(z⁻¹+(1-z)⁻¹)-1
      rw [hsum, mul_one_div, sub_nonneg]
      apply (le_div_iff₀ (mul_pos hz0 hz1)).2
      simpa using hquad
  have hlogp : 0 ≤ Real.log (p/(1-p)) := by
    apply Real.log_nonneg
    exact (le_div_iff₀ hp1).2 (by linarith)
  have hfp : 0 ≤ f p := by
    change 0 ≤ p * (1-p) * (Real.log p - Real.log (1-p)) - (p-p)
    rw [← Real.log_div hp0.ne' hp1.ne', sub_self, sub_zero]
    exact mul_nonneg (mul_nonneg hp0.le hp1.le) hlogp
  have hfx := hfp.trans (hmon (show p ∈ Set.Icc p x from ⟨le_rfl,hpx⟩)
    (show x ∈ Set.Icc p x from ⟨hpx,le_rfl⟩) hpx)
  change 0 ≤ p * (1-p) * (Real.log x - Real.log (1-x)) - (x-p) at hfx
  rw [← Real.log_div hx0.ne' hx1.ne'] at hfx
  exact sub_nonneg.mp hfx

#print axioms biased_logit_bound

/-- The logarithm of the derivative of the inverse entropy profile, at
the image of `x` under the biased bead. The slope is (x(1-x)ell/(b_p(x)(x-p))). -/
noncomputable def logProfileSlope (p x : ℝ) : ℝ :=
  (1-p)*Real.log x + p*Real.log (1-x)
  + Real.log (Real.log x - Real.log (1-x)) - Real.log (x-p)

theorem logProfileSlope_antitone {p : ℝ} (hp : 1/2 ≤ p) :
    AntitoneOn (logProfileSlope p) (Set.Ioo p 1) := by
  intro x hx y hy hxy
  let ell (t : ℝ) := Real.log t - Real.log (1-t)
  let D (t : ℝ) := (1-p)*t⁻¹ + p*((1-t)⁻¹ * (-1)) +
      (ell t)⁻¹*(t⁻¹-(1-t)⁻¹*(-1)) - (t-p)⁻¹
  have hD {t : ℝ} (ht : p < t) (ht1 : t < 1) :
      HasDerivAt (logProfileSlope p) (D t) t := by
    have ht0 : 0 < t := by linarith
    have ht10 : 0 < 1-t := by linarith
    have hel : 0 < ell t := by
      change 0 < Real.log t - Real.log (1-t)
      exact sub_pos.mpr (Real.strictMonoOn_log ht10 ht0 (by linarith))
    have h1 := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun z : ℝ => 1 - z) (-1) t := (hasDerivAt_id t).const_sub 1
    have h3 := (Real.hasDerivAt_log ht10.ne').comp t h2
    have h4 : HasDerivAt ell (t⁻¹-(1-t)⁻¹*(-1)) t := h1.sub h3
    have h5 := (Real.hasDerivAt_log hel.ne').comp t h4
    have h6 := (Real.hasDerivAt_log (sub_ne_zero.mpr ht.ne')).comp t ((hasDerivAt_id t).sub_const p)
    convert (((h1.const_mul (1-p)).add (h3.const_mul p)).add h5).sub h6 using 1
    · rfl
    · simp [D]
  have hnonpos {t : ℝ} (ht : p < t) (ht1 : t < 1) : D t ≤ 0 := by
    have ht0 : 0 < t := by linarith
    have ht10 : 0 < 1-t := by linarith
    have htp : 0 < t-p := sub_pos.mpr ht
    have hel : 0 < ell t := by
      change 0 < Real.log t - Real.log (1-t)
      exact sub_pos.mpr (Real.strictMonoOn_log ht10 ht0 (by linarith))
    have hcurv : (ell t)⁻¹ ≤ p*(1-p)/(t-p) := by
      rw [← one_div]
      apply (div_le_div_iff₀ hel htp).2
      rw [one_mul]
      have hb := biased_logit_bound hp ht.le ht1
      rw [Real.log_div ht0.ne' ht10.ne'] at hb
      exact hb
    have heq : t*(1-t)*D t = (ell t)⁻¹ - p*(1-p)/(t-p) := by
      simp only [D]
      field_simp [ht0.ne', ht10.ne', htp.ne', hel.ne']; ring
    exact nonpos_of_mul_nonpos_right (by rw [heq]; exact sub_nonpos.mpr hcurv) (mul_pos ht0 ht10)
  have hs : Set.Icc x y ⊆ Set.Ioo p 1 := by
    intro z hz
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc : ContinuousOn (logProfileSlope p) (Set.Icc x y) := by
    intro z hz
    exact (hD (hs hz).1 (hs hz).2).continuousAt.continuousWithinAt
  have hm : AntitoneOn (logProfileSlope p) (Set.Icc x y) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y) hc (f' := D)
    · intro z hz
      have hz' := hs (interior_subset hz)
      exact (hD hz'.1 hz'.2).hasDerivWithinAt
    · intro z hz
      have hz' := hs (interior_subset hz)
      exact hnonpos hz'.1 hz'.2
  exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy

#print axioms logProfileSlope_antitone

noncomputable def logBead (p x : ℝ) : ℝ :=
  p*Real.log x + (1-p)*Real.log (1-x)

noncomputable def beadPower (p r x : ℝ) : ℝ :=
  x ^ (p*r) * (1-x) ^ ((1-p)*r)

theorem logBead_antitone {p : ℝ} (hp : 1/2 ≤ p) :
    AntitoneOn (logBead p) (Set.Ioo p 1) := by
  intro x hx y hy hxy
  let D (z : ℝ) := (p-z)/(z*(1-z))
  have hpos {z : ℝ} (hz : z ∈ Set.Ioo p 1) : 0 < z := by linarith [hz.1]
  have hone {z : ℝ} (hz : z ∈ Set.Ioo p 1) : 0 < 1-z := by linarith [hz.2]
  have hd {z : ℝ} (hz : z ∈ Set.Ioo p 1) : HasDerivAt (logBead p) (D z) z := by
    have h1 := Real.hasDerivAt_log (hpos hz).ne'
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) z := (hasDerivAt_id z).const_sub 1
    have h3 := (Real.hasDerivAt_log (hone hz).ne').comp z h2
    convert (h1.const_mul p).add (h3.const_mul (1-p)) using 1
    · rfl
    · simp only [D]
      field_simp [(hpos hz).ne', (hone hz).ne']
      ring
  have hs : Set.Icc x y ⊆ Set.Ioo p 1 := by
    intro z hz
    exact ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hc : ContinuousOn (logBead p) (Set.Icc x y) := by
    intro z hz
    exact (hd (hs hz)).continuousAt.continuousWithinAt
  have hm : AntitoneOn (logBead p) (Set.Icc x y) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x y) hc (f' := D)
    · intro z hz
      exact (hd (hs (interior_subset hz))).hasDerivWithinAt
    · intro z hz
      have hz' := hs (interior_subset hz)
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz'.1.le) (mul_nonneg (hpos hz').le (hone hz').le)
  exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy

theorem beadPower_eq_exp {p r x : ℝ} (hx : 0 < x) (hx1 : 0 < 1-x) :
    beadPower p r x = Real.exp (r * logBead p x) := by
  rw [beadPower, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx1, ← Real.exp_add]
  congr 1
  unfold logBead
  ring

theorem hasDerivAt_beadPower {p r x : ℝ} (hx : 0 < x) (hx1 : 0 < 1-x) :
    HasDerivAt (beadPower p r)
      (beadPower p r x * r * ((p-x)/(x*(1-x)))) x := by
  have h1 := Real.hasDerivAt_log hx.ne'
  have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
  have h3 := (Real.hasDerivAt_log hx1.ne').comp x h2
  have h4 : HasDerivAt (logBead p) ((p-x)/(x*(1-x))) x := by
    convert (h1.const_mul p).add (h3.const_mul (1-p)) using 1
    · rfl
    · field_simp [hx.ne', hx1.ne']
      ring
  have h5 := (h4.const_mul r).exp
  rw [beadPower_eq_exp hx hx1]
  rw [mul_assoc]
  apply h5.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx, gt_mem_nhds (show x < 1 by linarith)] with t ht0 ht1
  exact beadPower_eq_exp ht0 (sub_pos.mpr ht1)

noncomputable def tangentSlope (p r x : ℝ) : ℝ :=
  Real.exp (logProfileSlope p x+(1-r)*logBead p x) / r

theorem tangentSlope_antitone {p r : ℝ} (hp : 1/2 ≤ p) (hr : 0 < r) (hr1 : r ≤ 1) :
    AntitoneOn (tangentSlope p r) (Set.Ioo p 1) := by
  intro x hx y hy hxy
  apply div_le_div_of_nonneg_right _ hr.le
  apply Real.exp_le_exp.mpr
  exact add_le_add (logProfileSlope_antitone hp hx hy hxy)
    (mul_le_mul_of_nonneg_left (logBead_antitone hp hx hy hxy) (sub_nonneg.mpr hr1))

theorem tangentSlope_mul_factor {p r x : ℝ} (hp : 1/2 ≤ p) (hr : 0 < r)
    (hx : p < x) (hx1 : x < 1) :
    tangentSlope p r x * (beadPower p r x * r * ((x-p)/(x*(1-x)))) =
      Real.log x - Real.log (1-x) := by
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1-x := sub_pos.mpr hx1
  have hxp : 0 < x-p := sub_pos.mpr hx
  have hell : 0 < Real.log x - Real.log (1-x) :=
    sub_pos.mpr (Real.strictMonoOn_log h1x hx0 (by linarith))
  rw [tangentSlope, beadPower_eq_exp hx0 h1x]
  have heq : logProfileSlope p x + (1-r)*logBead p x + r*logBead p x =
      Real.log x + Real.log (1-x) + Real.log (Real.log x - Real.log (1-x)) - Real.log (x-p) := by
    unfold logProfileSlope logBead
    ring
  calc
    _ = Real.exp (logProfileSlope p x + (1-r)*logBead p x + r*logBead p x) * ((x-p)/(x*(1-x))) := by
        simp only [Real.exp_add]
        field_simp [hr.ne', hx0.ne', h1x.ne']
    _ = _ := by
        rw [heq, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hx0, Real.exp_log h1x,
          Real.exp_log hell, Real.exp_log hxp]
        field_simp [hr.ne', hxp.ne', hx0.ne', h1x.ne']

#print axioms tangentSlope_antitone
#print axioms tangentSlope_mul_factor

/-- Direct global tangent bound for the unequal-bias interpolation, including
both endpoints of the inverse-entropy profile without differentiating there. -/
theorem heterogeneous_bead_tangent {p r x y : ℝ} (hp : 1/2 ≤ p) (hr : 0 < r)
    (hr1 : r ≤ 1) (hx : x ∈ Set.Icc p 1) (hy : y ∈ Set.Ioo p 1) :
    tangentSlope p r y * beadPower p r x - Real.binEntropy x ≤
      tangentSlope p r y * beadPower p r y - Real.binEntropy y := by
  let K := tangentSlope p r y
  let V (t : ℝ) := K * beadPower p r t - Real.binEntropy t
  let A (t : ℝ) := beadPower p r t * r * ((t-p)/(t*(1-t)))
  let D (t : ℝ) := A t * (tangentSlope p r t - K)
  have hder {t : ℝ} (ht : t ∈ Set.Ioo p 1) : HasDerivAt V (D t) t := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1-t := sub_pos.mpr ht.2
    have hh := Real.hasDerivAt_binEntropy ht0.ne' ht.2.ne
    have hb := hasDerivAt_beadPower (p := p) (r := r) ht0 ht1
    convert (hb.const_mul K).sub hh using 1
    change A t * (tangentSlope p r t - K) = _
    rw [mul_sub, mul_comm (A t) (tangentSlope p r t)]
    unfold A
    rw [tangentSlope_mul_factor hp hr ht.1 ht.2]
    have heq : (p-t)/(t*(1-t)) = -((t-p)/(t*(1-t))) := by rw [← neg_div, neg_sub]
    rw [heq]
    ring
  have hA {t : ℝ} (ht : t ∈ Set.Ioo p 1) : 0 ≤ A t := by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1-t := sub_pos.mpr ht.2
    have hp' : 0 ≤ beadPower p r t := by rw [beadPower_eq_exp ht0 ht1]; positivity
    exact mul_nonneg (mul_nonneg hp' hr.le)
      (div_nonneg (sub_nonneg.mpr ht.1.le) (mul_nonneg ht0.le ht1.le))
  have hcont : Continuous V := by
    have hp0 : 0 ≤ p := by linarith
    have hp1 : 0 ≤ 1-p := by linarith [hy.1, hy.2]
    have hcp : Continuous (beadPower p r) := by
      unfold beadPower
      exact (Real.continuous_rpow_const (mul_nonneg hp0 hr.le)).mul
        ((Real.continuous_rpow_const (mul_nonneg hp1 hr.le)).comp (continuous_const.sub continuous_id))
    exact (continuous_const.mul hcp).sub Real.binEntropy_continuous
  by_cases hxy : x ≤ y
  · have hms : MonotoneOn V (Set.Icc x y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
        hcont.continuousOn (f' := D)
      · intro z hz
        rw [interior_Icc] at hz
        exact (hder ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩).hasDerivWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hz' : z ∈ Set.Ioo p 1 := ⟨hx.1.trans_lt hz.1, hz.2.trans hy.2⟩
        exact mul_nonneg (hA hz') (sub_nonneg.mpr (tangentSlope_antitone hp hr hr1 hz' hy hz.2.le))
    exact hms ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  · have hyx := le_of_not_ge hxy
    have hms : AntitoneOn V (Set.Icc y x) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc y x)
        hcont.continuousOn (f' := D)
      · intro z hz
        rw [interior_Icc] at hz
        exact (hder ⟨hy.1.trans hz.1, hz.2.trans_le hx.2⟩).hasDerivWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        have hz' : z ∈ Set.Ioo p 1 := ⟨hy.1.trans hz.1, hz.2.trans_le hx.2⟩
        exact mul_nonpos_of_nonneg_of_nonpos (hA hz')
          (sub_nonpos.mpr (tangentSlope_antitone hp hr hr1 hy hz' hz.1.le))
    exact hms ⟨le_rfl,hyx⟩ ⟨hyx,le_rfl⟩ hyx

#print axioms heterogeneous_bead_tangent

theorem bead_eq_exp_neg_entropy {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    beadPower p 1 p = Real.exp (-Real.binEntropy p) := by
  rw [beadPower_eq_exp hp0 (sub_pos.mpr hp1), Real.binEntropy, Real.log_inv, Real.log_inv]
  unfold logBead
  congr 1
  ring

theorem bead_preimage {p g : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hg : g ∈ Set.Icc 0 (Real.exp (-Real.binEntropy p))) :
    ∃ x ∈ Set.Icc p 1, beadPower p 1 x = g := by
  have hcont : Continuous (beadPower p 1) := by
    unfold beadPower
    exact (Real.continuous_rpow_const (mul_nonneg hp0.le zero_le_one)).mul
      ((Real.continuous_rpow_const (mul_nonneg (sub_nonneg.mpr hp1.le) zero_le_one)).comp
        (continuous_const.sub continuous_id))
  have h1 : beadPower p 1 1 = 0 := by
    simp only [beadPower, mul_one, sub_self, Real.one_rpow, one_mul]
    exact Real.zero_rpow (sub_pos.mpr hp1).ne'
  have hm : g ∈ Set.Icc (beadPower p 1 1) (beadPower p 1 p) := by
    rw [h1, bead_eq_exp_neg_entropy hp0 hp1]
    exact hg
  exact intermediate_value_Icc' hp1.le hcont.continuousOn hm

theorem beadPower_eq_rpow {p r x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    beadPower p r x = beadPower p 1 x ^ r := by
  unfold beadPower
  rw [mul_one, mul_one, Real.mul_rpow (Real.rpow_nonneg hx p) (Real.rpow_nonneg (sub_nonneg.mpr hx1) (1-p)), Real.rpow_mul hx,
    Real.rpow_mul (sub_nonneg.mpr hx1)]

/-- The explicitly calibrated one-site clock gives the exact slope in the
weighted interpolation. This is written with x=(1+tanh(a/r))/2. -/
theorem tangentSlope_eq_shifted_clock {p r y a x : ℝ} (hp : 1/2 ≤ p) (hr : 0 < r)
    (hx : p < x) (hx1 : x < 1) (ha : a = r*y)
    (hlogit : Real.log x-Real.log (1-x) = 2*y) :
    tangentSlope p r x =
      Real.exp (-(2*p-1)*a) * Real.exp (a-r*Real.log x) *
      ((2*y*x*(1-x)/r)/(x-p)) := by
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1-x := sub_pos.mpr hx1
  have hxp : 0 < x-p := sub_pos.mpr hx
  let α := Real.exp (-(2*p-1)*a)
  let L := Real.exp (a-r*Real.log x)
  let A := beadPower p r x
  have hA : 0 < A := by unfold A; rw [beadPower_eq_exp hx0 h1x]; positivity
  have hcal : α*L*A = 1 := by
    unfold α L A
    rw [beadPower_eq_exp hx0 h1x, ← Real.exp_add, ← Real.exp_add]
    have harg : -(2*p-1)*a + (a-r*Real.log x) + r*logBead p x = 0 := by
      unfold logBead
      linear_combination (2-2*p)*ha - r*(1-p)*hlogit
    rw [harg, Real.exp_zero]
  have hfac : 0 < A * r * ((x-p)/(x*(1-x))) :=
    mul_pos (mul_pos hA hr) (div_pos hxp (mul_pos hx0 h1x))
  apply (mul_right_cancel₀ hfac.ne')
  change tangentSlope p r x * (A*r*((x-p)/(x*(1-x)))) =
      α*L*((2*y*x*(1-x)/r)/(x-p))*(A*r*((x-p)/(x*(1-x))))
  rw [tangentSlope_mul_factor hp hr hx hx1, hlogit]
  have heq :
      α*L*((2*y*x*(1-x)/r)/(x-p))*(A*r*((x-p)/(x*(1-x)))) =
        α*L*A*(2*y) := by
    field_simp [hr.ne', hxp.ne', hx0.ne', h1x.ne']
  rw [heq, hcal, one_mul]

/-- Derivative identities for the biased clock. The stable logistic
coordinate x is interchangeable with the paper's z=2x−1. -/
theorem biased_clock_derivatives {L x : ℝ → ℝ} {α p x0 t σ dx : ℝ}
    (hl : HasDerivAt L (-σ * L t) t) (hx : HasDerivAt x dx t)
    (hden : x0 ≠ p) (hxt : x t ≠ p) :
    let Φ := fun s => L s * (x s-p)/(x0-p)
    let w := fun s => α*(Φ s-L s)
    let c := -σ+dx/(x t-p)
    let dw := α*(c*Φ t+σ*L t)
    HasDerivAt Φ (c*Φ t) t ∧ HasDerivAt w dw t ∧
      dw-c*w t = α*L t*(dx/(x t-p)) := by
  dsimp only
  have hΦ : HasDerivAt (fun s => L s * (x s-p)/(x0-p))
      ((-σ + dx / (x t - p)) * (L t * (x t-p)/(x0-p))) t := by
    have hraw := (hl.mul (hx.sub_const p)).div_const (x0-p)
    convert hraw using 1
    · field_simp [sub_ne_zero.mpr hden, sub_ne_zero.mpr hxt]
  refine ⟨hΦ, ?_, ?_⟩
  · convert (hΦ.sub hl).const_mul α using 1
    · ring
  · ring

#print axioms bead_preimage
#print axioms beadPower_eq_rpow
#print axioms tangentSlope_eq_shifted_clock
#print axioms biased_clock_derivatives

/-- Exact manuscript coefficient inequality at an arbitrary Gibbs-resource
value g. The entropy cost is written in preimage form; h(b_p⁻¹(g))
requires no inverse derivative. -/
theorem shifted_clock_tangent {p r y a x g u : ℝ} (hp : 1/2 ≤ p) (hr : 0 < r)
    (hr1 : r ≤ 1) (hx : p < x) (hx1 : x < 1) (ha : a = r*y)
    (hlogit : Real.log x-Real.log (1-x) = 2*y)
    (hu : u ∈ Set.Icc p 1) (hg : beadPower p 1 u = g) :
    let rate := (2*y*x*(1-x)/r)/(x-p)
    let K := Real.exp (-(2*p-1)*a) * Real.exp (a-r*Real.log x) * rate
    K*g^r - Real.binEntropy u ≤ -Real.binEntropy x + rate := by
  dsimp only
  rw [← tangentSlope_eq_shifted_clock hp hr hx hx1 ha hlogit]
  have hu0 : 0 ≤ u := by linarith [hu.1]
  rw [← hg, ← beadPower_eq_rpow hu0 hu.2]
  have hb := heterogeneous_bead_tangent hp hr hr1 hu (show x ∈ Set.Ioo p 1 from ⟨hx,hx1⟩)
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1-x := sub_pos.mpr hx1
  have hxp : 0 < x-p := sub_pos.mpr hx
  have hf : 0 < r*((x-p)/(x*(1-x))) :=
    mul_pos hr (div_pos hxp (mul_pos hx0 h1x))
  have he : tangentSlope p r x * beadPower p r x = (2*y*x*(1-x)/r)/(x-p) := by
    apply mul_right_cancel₀ hf.ne'
    rw [mul_assoc, ← mul_assoc (beadPower p r x), tangentSlope_mul_factor hp hr hx hx1, hlogit]
    field_simp [hr.ne',hxp.ne',hx0.ne',h1x.ne']
  rw [he] at hb
  linarith only [hb]

#print axioms shifted_clock_tangent

noncomputable def scalarClockY (a t : ℝ) : ℝ := a/(1-t)
noncomputable def scalarClockU (a t : ℝ) : ℝ := Real.exp (-2*scalarClockY a t)
noncomputable def scalarClockX (a t : ℝ) : ℝ := 1/(1+scalarClockU a t)
noncomputable def scalarClockL (a t : ℝ) : ℝ :=
  Real.exp (a+(1-t)*Real.log (1+scalarClockU a t))

theorem scalarClockX_pos_lt_one (a t : ℝ) : 0 < scalarClockX a t ∧ scalarClockX a t < 1 := by
  have hu : 0 < scalarClockU a t := Real.exp_pos _
  have hd : 0 < 1+scalarClockU a t := by linarith
  unfold scalarClockX
  exact ⟨div_pos one_pos hd, (div_lt_iff₀ hd).mpr (by linarith)⟩

theorem scalarClockX_logit (a t : ℝ) :
    Real.log (scalarClockX a t) - Real.log (1-scalarClockX a t) = 2*scalarClockY a t := by
  have hu : 0 < scalarClockU a t := Real.exp_pos _
  have hd : 0 < 1+scalarClockU a t := by linarith
  unfold scalarClockX
  have hj : 1-1/(1+scalarClockU a t) = scalarClockU a t/(1+scalarClockU a t) := by
    field_simp [hd.ne']
    ring
  rw [hj, Real.log_div one_ne_zero hd.ne', Real.log_div hu.ne' hd.ne',
    Real.log_one, scalarClockU, Real.log_exp]
  ring

theorem scalarClockL_eq (a t : ℝ) :
    scalarClockL a t = Real.exp (a-(1-t)*Real.log (scalarClockX a t)) := by
  have hh : 0 < 1+scalarClockU a t := by linarith [show 0 < scalarClockU a t from Real.exp_pos _]
  rw [scalarClockL, scalarClockX, Real.log_div one_ne_zero hh.ne', Real.log_one]
  congr 1
  ring

theorem scalarClockY_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (scalarClockY a) (scalarClockY a t/(1-t)) t := by
  have hr : 0 < 1-t := sub_pos.mpr ht
  have hd := (hasDerivAt_const t a).div
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) hr.ne'
  convert hd using 1
  · rfl
  · change (a/(1-t))/(1-t) = (0*(1-t)-a*(0-1))/(1-t)^2
    field_simp [hr.ne']
    ring

theorem scalarClockU_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (scalarClockU a) ((-2*scalarClockY a t/(1-t))*scalarClockU a t) t := by
  have h := ((scalarClockY_derivative a ht).const_mul (-2)).exp
  convert h using 1
  · rfl
  · unfold scalarClockU
    ring

theorem scalarClockX_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (scalarClockX a)
      (2*scalarClockY a t*scalarClockX a t*(1-scalarClockX a t)/(1-t)) t := by
  have hd : 0 < 1+scalarClockU a t := by linarith [show 0 < scalarClockU a t from Real.exp_pos _]
  have h := (hasDerivAt_const t (1:ℝ)).div
    ((scalarClockU_derivative a ht).const_add 1) hd.ne'
  convert h using 1
  · rfl
  · unfold scalarClockX
    field_simp [(sub_pos.mpr ht).ne',hd.ne']
    ring

theorem scalarClockX_monotone {a : ℝ} (ha : 0 ≤ a) {s t : ℝ} (hst : s ≤ t) (ht : t < 1) :
    scalarClockX a s ≤ scalarClockX a t := by
  have hy : scalarClockY a s ≤ scalarClockY a t := by
    apply div_le_div_of_nonneg_left ha (sub_pos.mpr ht)
    linarith
  have hu : scalarClockU a t ≤ scalarClockU a s := Real.exp_le_exp.mpr (by linarith)
  unfold scalarClockX
  exact div_le_div_of_nonneg_left zero_le_one
    (by linarith [show 0 < scalarClockU a t from Real.exp_pos _]) (by linarith)

theorem scalarClockL_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (scalarClockL a)
      (-Real.binEntropy (scalarClockX a t) * scalarClockL a t) t := by
  let x := scalarClockX a t
  let y := scalarClockY a t
  let r := 1-t
  have hr : 0 < r := sub_pos.mpr ht
  obtain ⟨hx0,hx1⟩ : 0 < x ∧ x < 1 := scalarClockX_pos_lt_one a t
  have he : Real.binEntropy x = -Real.log x+(1-x)*(2*y) := by
    have hl : Real.log x - Real.log (1-x) = 2*y := scalarClockX_logit a t
    rw [Real.binEntropy, Real.log_inv, Real.log_inv, ← hl]
    ring
  have hf : (fun z => Real.exp (a-(1-z)*Real.log (scalarClockX a z))) = scalarClockL a := by
    ext z
    exact (scalarClockL_eq a z).symm
  have hd := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul
    ((scalarClockX_derivative a ht).log hx0.ne')).const_sub a
  have h := hd.exp
  change HasDerivAt (fun z => Real.exp (a-(1-z)*Real.log (scalarClockX a z))) _ t at h
  rw [hf] at h
  convert h using 1
  change (-Real.binEntropy x * scalarClockL a t) =
    Real.exp (a-r*Real.log x) * (-((0-1)*Real.log x+r*((2*y*x*(1-x)/r)/x)))
  rw [he, ← scalarClockL_eq a t]
  field_simp [hx0.ne',hr.ne']
  ring

#print axioms scalarClockX_monotone
#print axioms scalarClockL_derivative

noncomputable def biasedD (p a t : ℝ) : ℝ :=
  scalarClockL a t*(scalarClockX a t-p)/(scalarClockX a 0-p)

noncomputable def biasedW (p a t : ℝ) : ℝ :=
  Real.exp (-(2*p-1)*a)*(biasedD p a t-scalarClockL a t)

noncomputable def biasedC (p a t : ℝ) : ℝ :=
  -Real.binEntropy (scalarClockX a t) +
  (2*scalarClockY a t*scalarClockX a t*(1-scalarClockX a t)/(1-t))/(scalarClockX a t-p)

noncomputable def biasedDW (p a t : ℝ) : ℝ :=
  Real.exp (-(2*p-1)*a)*(biasedC p a t*biasedD p a t +
    Real.binEntropy (scalarClockX a t)*scalarClockL a t)

theorem biasedClock_ready {p a t : ℝ} (hp : 1/2 ≤ p) (ha : 0 ≤ a)
    (hpa : p < scalarClockX a 0) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ biasedW p a t ∧ 0 < biasedD p a t ∧
    HasDerivAt (biasedW p a) (biasedDW p a t) t ∧
    HasDerivAt (biasedD p a) (biasedC p a t * biasedD p a t) t ∧
    (∀ g u, u ∈ Set.Icc p 1 → beadPower p 1 u = g →
      (biasedDW p a t-biasedC p a t*biasedW p a t)*g^(1-t)-Real.binEntropy u ≤ biasedC p a t) := by
  have hx := scalarClockX_monotone ha ht.1.le ht.2
  have hpx := hpa.trans_le hx
  have Lp : 0 < scalarClockL a t := Real.exp_pos _
  have hD : 0 < biasedD p a t := div_pos (mul_pos Lp (sub_pos.mpr hpx)) (sub_pos.mpr hpa)
  have hW : 0 ≤ biasedW p a t := by
    unfold biasedW
    apply mul_nonneg (Real.exp_pos _).le
    rw [sub_nonneg, biasedD, le_div_iff₀ (sub_pos.mpr hpa)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hx p) Lp.le
  obtain ⟨hD',hW',hK⟩ := biased_clock_derivatives (α := Real.exp (-(2*p-1)*a))
    (p := p) (x0 := scalarClockX a 0) (scalarClockL_derivative a ht.2)
    (scalarClockX_derivative a ht.2) hpa.ne' hpx.ne'
  refine ⟨hW,hD,hW',hD',?_⟩
  intro g u hu hg
  have hKa : biasedDW p a t-biasedC p a t*biasedW p a t =
      Real.exp (-(2*p-1)*a)*scalarClockL a t*
      ((2*scalarClockY a t*scalarClockX a t*(1-scalarClockX a t)/(1-t))/(scalarClockX a t-p)) := hK
  rw [hKa, scalarClockL_eq]
  apply shifted_clock_tangent hp (sub_pos.mpr ht.2) (by linarith [ht.1]) hpx
    (scalarClockX_pos_lt_one a t).2 _ (scalarClockX_logit a t) hu hg
  unfold scalarClockY
  field_simp [(sub_pos.mpr ht.2).ne']

#print axioms biasedClock_ready

open Filter
open scoped Topology

theorem biasedClock_at_zero {p a : ℝ} (hpa : p < scalarClockX a 0) :
    biasedW p a 0 = 0 ∧ biasedD p a 0 = Real.exp a / scalarClockX a 0 := by
  have hd : biasedD p a 0 = scalarClockL a 0 := by
    unfold biasedD
    exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr hpa.ne')
  rw [biasedW, hd, sub_self, mul_zero, scalarClockL_eq]
  have hx := (scalarClockX_pos_lt_one a 0).1
  simp only [sub_zero, one_mul]
  rw [Real.exp_sub, Real.exp_log hx]
  exact ⟨trivial,rfl⟩

theorem scalarClockU_right_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => scalarClockU a t) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => (1-t)/(1-t+2*a)) 1 := by
    apply ContinuousAt.div <;> first | fun_prop | simp [ha.ne']
  have hlim := hc.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hlim' : Tendsto (fun t : ℝ => (1-t)/(1-t+2*a)) (𝓝[<] 1) (𝓝 0) := by
    simpa using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
  · exact Filter.Eventually.of_forall (fun t => (show 0 < scalarClockU a t from Real.exp_pos _).le)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hr : 0 < 1-t := sub_pos.mpr ht
    have hy : 0 < scalarClockY a t := div_pos ha hr
    have he := Real.add_one_le_exp (2*scalarClockY a t)
    have h2 : 0 < 1 + 2*scalarClockY a t := by linarith
    unfold scalarClockU
    rw [show -2*scalarClockY a t = -(2*scalarClockY a t) by ring, Real.exp_neg]
    have hhi : (Real.exp (2*scalarClockY a t))⁻¹ ≤ (1+2*scalarClockY a t)⁻¹ := by
      apply inv_anti₀ h2
      linarith
    convert hhi using 1
    unfold scalarClockY
    field_simp [hr.ne']

theorem scalarClockXL_right_limits {a : ℝ} (ha : 0 < a) :
    Tendsto (scalarClockX a) (𝓝[<] (1:ℝ)) (𝓝 1) ∧
    Tendsto (scalarClockL a) (𝓝[<] (1:ℝ)) (𝓝 (Real.exp a)) := by
  have hU := scalarClockU_right_limit ha
  have hU1 : Tendsto (fun t => 1+scalarClockU a t) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hU
  have h1X : Tendsto (scalarClockX a) (𝓝[<] (1:ℝ)) (𝓝 1) := by
    unfold scalarClockX
    simpa using (show Tendsto (fun t => 1/(1+scalarClockU a t)) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)/1))
      from tendsto_const_nhds.div hU1 one_ne_zero)
  have hr : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝 0) := by
    have hh : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
    simpa using hh.tendsto.mono_left
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
  have hlog : Tendsto (fun t => Real.log (1+scalarClockU a t)) (𝓝[<] (1:ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hU1
  have hL : Tendsto (fun t => a+(1-t)*Real.log (1+scalarClockU a t)) (𝓝[<] 1) (𝓝 a) := by
    simpa using tendsto_const_nhds.add (hr.mul hlog)
  exact ⟨h1X, (Real.continuous_exp.continuousAt (x := a)).tendsto.comp hL⟩

theorem biasedClock_right_limits {p a : ℝ} (ha : 0 < a) (hpa : p < scalarClockX a 0) :
    let D₁ := Real.exp a*(1-p)/(scalarClockX a 0-p)
    let W₁ := Real.exp (-(2*p-1)*a)*(D₁-Real.exp a)
    Tendsto (biasedD p a) (𝓝[<] (1:ℝ)) (𝓝 D₁) ∧
    Tendsto (biasedW p a) (𝓝[<] (1:ℝ)) (𝓝 W₁) := by
  dsimp only
  obtain ⟨hx,hL⟩ := scalarClockXL_right_limits ha
  have hd : Tendsto (biasedD p a) (𝓝[<] (1:ℝ))
      (𝓝 (Real.exp a*(1-p)/(scalarClockX a 0-p))) :=
    ((hL.mul (hx.sub tendsto_const_nhds)).div tendsto_const_nhds (sub_ne_zero.mpr hpa.ne'))
  exact ⟨hd,tendsto_const_nhds.mul (hd.sub hL)⟩

#print axioms biasedClock_at_zero
#print axioms biasedClock_right_limits

theorem biasedClock_endpoint_normalization {p a : ℝ} (hpa : p < scalarClockX a 0) :
    let x := scalarClockX a 0
    let D₁ := Real.exp a*(1-p)/(x-p)
    let d := Real.exp (-(2*p-1)*a)*(D₁-Real.exp a)
    D₁ / biasedD p a 0 = x + d * beadPower p 1 x ∧
      d * beadPower p 1 x = x*(1-x)/(x-p) ∧ 0 < d := by
  dsimp only
  let x := scalarClockX a 0
  let α := Real.exp (-(2*p-1)*a)
  let b := beadPower p 1 x
  let D := Real.exp a*(1-p)/(x-p)
  let d := α*(D-Real.exp a)
  have hx0 : 0 < x := (scalarClockX_pos_lt_one a 0).1
  have hx1 : x < 1 := (scalarClockX_pos_lt_one a 0).2
  have h1x : 0 < 1-x := sub_pos.mpr hx1
  have hxp : 0 < x-p := sub_pos.mpr hpa
  have ha : Real.log x - Real.log (1-x) = 2*a := by
    simpa [x,scalarClockY] using scalarClockX_logit a 0
  have hb : α*b*Real.exp a = x := by
    unfold α b
    rw [beadPower_eq_exp hx0 h1x, one_mul, ← Real.exp_add, ← Real.exp_add]
    have he : -(2*p-1)*a + logBead p x + a = Real.log x := by
      unfold logBead
      linear_combination -(1-p)*ha
    rw [he, Real.exp_log hx0]
  have hD : D = Real.exp a * ((1-p)/(x-p)) := by unfold D; ring
  have hd : d*b = x*(1-x)/(x-p) := by
    unfold d
    rw [hD]
    calc
      _ = (α*b*Real.exp a)*((1-p)/(x-p)-1) := by ring
      _ = _ := by rw [hb]; field_simp [hxp.ne']; ring
  change D/biasedD p a 0 = x+d*b ∧ d*b = _ ∧ 0 < d
  refine ⟨?_,hd,?_⟩
  · rw [(biasedClock_at_zero hpa).2, hd, hD]
    change Real.exp a * ((1-p)/(x-p)) / (Real.exp a/x) = x+x*(1-x)/(x-p)
    field_simp [(Real.exp_pos a).ne', hx0.ne', hxp.ne']
    ring
  · have hb0 : 0 < b := by unfold b; rw [beadPower_eq_exp hx0 h1x]; positivity
    exact pos_of_mul_pos_left (by rw [hd]; exact div_pos (mul_pos hx0 h1x) hxp) hb0.le

#print axioms biasedClock_endpoint_normalization
end HeterogeneousPlatypus
