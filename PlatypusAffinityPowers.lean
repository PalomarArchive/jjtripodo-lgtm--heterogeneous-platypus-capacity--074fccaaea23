module
public import PlatypusUniformGrid
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace PlatypusAffinityPowers
open MeasureTheory Set Filter
open scoped Topology

theorem hasDeriv_low {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => 2 * x ^ (1/2:ℝ)) (t ^ (-(1/2):ℝ)) t := by
  convert (Real.hasDerivAt_rpow_const (p := (1/2:ℝ)) (Or.inl ht.ne')).const_mul 2 using 1
  norm_num
  ring

theorem hasDeriv_high {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -2 * x ^ (-(1/2):ℝ)) (t ^ (-(3/2):ℝ)) t := by
  convert (Real.hasDerivAt_rpow_const (p := (-(1/2):ℝ)) (Or.inl ht.ne')).const_mul (-2) using 1
  norm_num
  ring

theorem power_low {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (-(1/2):ℝ)) (Ioc 0 c) ∧
      (∫ x in Ioc 0 c, x ^ (-(1/2):ℝ)) = 2 * c ^ (1/2:ℝ) := by
  have hcont : ContinuousOn (fun x : ℝ => 2 * x ^ (1/2:ℝ)) (Icc 0 c) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr (by norm_num)))).continuousOn
  have hd : ∀ x ∈ Ioo 0 c, HasDerivAt (fun z : ℝ => 2*z^(1/2:ℝ)) (x^(-(1/2):ℝ)) x :=
    fun _ h => hasDeriv_low h.1
  have h := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd
    (fun x hx => Real.rpow_nonneg hx.1.le _)
  refine ⟨h,?_⟩
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le).2 h
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le hcont hd hint
  rw [intervalIntegral.integral_of_le hc.le] at hr
  rw [hr, Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0), mul_zero, sub_zero]

theorem power_high {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => x ^ (-(3/2):ℝ)) (Ioi c) ∧
      (∫ x in Ioi c, x ^ (-(3/2):ℝ)) = 2 * c ^ (-(1/2):ℝ) := by
  have hd : ∀ x ∈ Ici c, HasDerivAt (fun z : ℝ => -2*z^(-(1/2):ℝ)) (x^(-(3/2):ℝ)) x :=
    fun _ h => hasDeriv_high (hc.trans_le h)
  have hp : ∀ x ∈ Ioi c, 0 ≤ x ^ (-(3/2):ℝ) := fun _ h => Real.rpow_nonneg (hc.trans h).le _
  have hh : Tendsto (fun x : ℝ => -2*x^(-(1/2):ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).const_mul (-2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hh,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hh]
  ring

#print axioms power_low
#print axioms power_high
end PlatypusAffinityPowers
