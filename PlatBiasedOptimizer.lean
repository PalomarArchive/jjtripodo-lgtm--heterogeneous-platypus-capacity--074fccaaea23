module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PlatBiasedFlow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace HeterogeneousPlatypus
open Finset Filter Set
open scoped Topology

theorem bead_pair_eq {p x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    beadPower p 1 x * beadPower (1-p) 1 x = x*(1-x) := by
  have h1x := sub_pos.mpr hx1
  rw [beadPower_eq_exp hx0 h1x, beadPower_eq_exp hx0 h1x, one_mul, one_mul, ← Real.exp_add]
  have he : logBead p x + logBead (1-p) x = Real.log x + Real.log (1-x) := by
    unfold logBead
    ring
  rw [he, Real.exp_add, Real.exp_log hx0, Real.exp_log h1x]

theorem scalar_entry_clock {x : ℝ} (hx : 1/2 < x) (hx1 : x < 1) :
    ∃ a : ℝ, 0 < a ∧ scalarClockX a 0 = x := by
  have hx0 : 0 < x := by linarith
  have h1x : 0 < 1-x := sub_pos.mpr hx1
  let a := (Real.log x-Real.log (1-x))/2
  have ha : 0 < a := div_pos (sub_pos.mpr (Real.strictMonoOn_log h1x hx0 (by linarith))) (by norm_num)
  refine ⟨a,ha,?_⟩
  unfold scalarClockX scalarClockU scalarClockY
  rw [sub_zero,div_one]
  have he : -2*a = Real.log (1-x)-Real.log x := by unfold a; ring
  rw [he,Real.exp_sub, Real.exp_log h1x,Real.exp_log hx0]
  field_simp [hx0.ne']
  ring

theorem prescribed_clock_weight {p d : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (hd : 0 < d) : ∃ a : ℝ, 0 < a ∧ p < scalarClockX a 0 ∧ endpointW p a = d := by
  have hp0 : 0 < p := by linarith
  let F (x : ℝ) := d*(x-p)-beadPower (1-p) 1 x
  have hC : Continuous F := by
    unfold F beadPower
    have h₁ : 0 ≤ (1-p)*(1:ℝ) := mul_nonneg (sub_nonneg.mpr hp1.le) zero_le_one
    have h₂ : 0 ≤ (1-(1-p))*(1:ℝ) := by linarith
    exact (continuous_const.mul (continuous_id.sub continuous_const)).sub
      ((Real.continuous_rpow_const h₁).mul
        ((Real.continuous_rpow_const h₂).comp (continuous_const.sub continuous_id)))
  have hFp : F p < 0 := by
    unfold F
    rw [sub_self,mul_zero,zero_sub,neg_lt_zero,beadPower_eq_exp hp0 (sub_pos.mpr hp1)]
    positivity
  have hF1 : 0 < F 1 := by
    have h₁ : 0 < 1-(1-p) := by linarith
    unfold F beadPower
    rw [mul_one,mul_one,Real.one_rpow,sub_self,Real.zero_rpow h₁.ne',mul_zero,sub_zero]
    positivity
  obtain ⟨x,hx,hr⟩ := intermediate_value_Icc hp1.le hC.continuousOn
    (show (0:ℝ) ∈ Icc (F p) (F 1) from ⟨hFp.le,hF1.le⟩)
  have hpx : p < x := by
    apply lt_of_le_of_ne hx.1
    intro h
    have hh : F p = 0 := h ▸ hr
    exact hFp.ne hh
  have hx1 : x < 1 := by
    apply lt_of_le_of_ne hx.2
    intro h
    exact hF1.ne' (by simpa [h] using hr)
  have hx0 : 0 < x := hp0.trans hpx
  obtain ⟨a,ha,hxa⟩ := scalar_entry_clock (hp.trans_lt hpx) hx1
  have hpa : p < scalarClockX a 0 := by rwa [hxa]
  refine ⟨a,ha,hpa,?_⟩
  have hstat : endpointW p a * beadPower p 1 x = x*(1-x)/(x-p) := by
    have h := (biasedClock_endpoint_normalization hpa).2.1
    change endpointW p a * beadPower p 1 (scalarClockX a 0) = _ at h
    rwa [hxa] at h
  have hFx : d*(x-p) = beadPower (1-p) 1 x := sub_eq_zero.mp hr
  have hprod : d * beadPower p 1 x = x*(1-x)/(x-p) := by
    apply (eq_div_iff (sub_pos.mpr hpx).ne').2
    rw [mul_right_comm, hFx, mul_comm, bead_pair_eq hx0 hx1]
  have hb : 0 < beadPower p 1 x := by rw [beadPower_eq_exp hx0 (sub_pos.mpr hx1)]; positivity
  exact mul_right_cancel₀ hb.ne' (hstat.trans hprod.symm)

#print axioms prescribed_clock_weight

theorem beadRatio_tangent {p x u : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx0 : 0 < x) (hx1 : x < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    beadPower p 1 u ≤ beadPower p 1 x * (p*(u/x)+(1-p)*((1-u)/(1-x))) := by
  have h1x := sub_pos.mpr hx1
  have ham : (u/x)^p*((1-u)/(1-x))^(1-p) ≤ p*(u/x)+(1-p)*((1-u)/(1-x)) := by
    let W : Fin 2 → ℝ := ![p,1-p]
    let A : Fin 2 → ℝ := ![u/x,(1-u)/(1-x)]
    have h := Real.geom_mean_le_arith_mean_weighted Finset.univ W A
      (fun i _ => by fin_cases i <;> simp [W,hp0,hp1])
      (by rw [Fin.sum_univ_two]; change p+(1-p)=1; ring)
      (fun i _ => by
        fin_cases i
        · exact div_nonneg hu0 hx0.le
        · exact div_nonneg (sub_nonneg.mpr hu1) h1x.le)
    rw [Fin.prod_univ_two,Fin.sum_univ_two] at h
    exact h
  rw [Real.div_rpow hu0 hx0.le, Real.div_rpow (sub_nonneg.mpr hu1) h1x.le, div_mul_div_comm] at ham
  have hb : 0 < x^p*(1-x)^(1-p) := mul_pos (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos h1x _)
  simp only [beadPower,mul_one]
  rw [mul_comm (x^p*(1-x)^(1-p))]
  exact (div_le_iff₀ hb).mp ham

theorem calibrated_clock_maximizes {p a : ℝ} (hp : 1/2 ≤ p) (hpa : p < scalarClockX a 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    let x := scalarClockX a 0
    let d := endpointW p a
    u+d*beadPower p 1 u ≤ x+d*beadPower p 1 x := by
  dsimp only
  let x := scalarClockX a 0
  let d := endpointW p a
  have hp0 : 0 ≤ p := by linarith
  have hx0 : 0 < x := (scalarClockX_pos_lt_one a 0).1
  have hx1 : x < 1 := (scalarClockX_pos_lt_one a 0).2
  have hp1 : p < 1 := hpa.trans hx1
  have hxp : 0 < x-p := sub_pos.mpr hpa
  have h1x := sub_pos.mpr hx1
  obtain ⟨_,hstat,hd⟩ := biasedClock_endpoint_normalization hpa
  change d*beadPower p 1 x = x*(1-x)/(x-p) at hstat
  have hd' : 0 < d := hd
  have h := mul_le_mul_of_nonneg_left (beadRatio_tangent hp0 hp1.le hx0 hx1 hu0 hu1) hd'.le
  rw [← mul_assoc, hstat] at h
  have he :
      u+(x*(1-x)/(x-p))*(p*(u/x)+(1-p)*((1-u)/(1-x))) =
        x+x*(1-x)/(x-p) := by
    field_simp [hx0.ne',hxp.ne',h1x.ne']
    ring
  calc
    u+d*beadPower p 1 u ≤ u+(x*(1-x)/(x-p))*(p*(u/x)+(1-p)*((1-u)/(1-x))) := by linarith only [h]
    _ = x+d*beadPower p 1 x := by rw [he, hstat]

#print axioms beadRatio_tangent
#print axioms calibrated_clock_maximizes

/-- Fully specialized scalar all-site endpoint bound with arbitrary positive
site weights, exact certified maximizers, and only the linear-algebra
hypotheses of the physical Gibbs application remaining. -/
theorem prescribed_biased_scalar_tensor_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p d : ι → ℝ) (T E : Finset ι → ℝ → ℝ)
    (G X : Finset ι → ι → ℝ → ℝ) (T₀ T₁ : Finset ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) (hd : ∀ i, 0 < d i)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * (G S i t)^(1-t))
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, Real.binEntropy (X S i t)) ≤ E S t)
    (hX : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → X S i t ∈ Icc (p i) 1)
    (hG : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → beadPower (p i) 1 (X S i t) = G S i t)
    (ht0 : ∀ S, Tendsto (T S) (𝓝[>] (0:ℝ)) (𝓝 (T₀ S)))
    (ht1 : ∀ S, Tendsto (T S) (𝓝[<] (1:ℝ)) (𝓝 (T₁ S))) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (p i) 1) ∧
      (∀ i u, u ∈ Icc (0:ℝ) 1 →
        u+d i*beadPower (p i) 1 u ≤ x i+d i*beadPower (p i) 1 (x i)) ∧
      (∑ S, (∏ i ∈ Finset.univ \ S,d i)*T₁ S) ≤
        T₀ Finset.univ * ∏ i, (x i+d i*beadPower (p i) 1 (x i)) := by
  have hA (i : ι) := prescribed_clock_weight (hp i).1 (hp i).2 (hd i)
  choose a ha hpa he using hA
  let x i := scalarClockX (a i) 0
  refine ⟨x,fun i => ⟨hpa i,(scalarClockX_pos_lt_one _ _).2⟩,?_,?_⟩
  · intro i u hu
    rw [← he i]
    exact calibrated_clock_maximizes (hp i).1 (hpa i) hu.1 hu.2
  · have h := biased_scalar_tensor_bound p a T E G X T₀ T₁ (fun i => (hp i).1) ha hpa
      hT hT0 hpair hE hX hG ht0 ht1
    simp_rw [he] at h
    exact h

#print axioms prescribed_biased_scalar_tensor_bound
end HeterogeneousPlatypus
