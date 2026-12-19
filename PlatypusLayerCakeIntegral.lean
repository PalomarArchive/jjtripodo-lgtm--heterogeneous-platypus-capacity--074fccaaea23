module
public import PlatypusLayerCakeFinite
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section
namespace PlatypusLayerCakeIntegral
open Set MeasureTheory
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι] [MeasurableSpace ℝ]

noncomputable def thresholdCount (e : ι → ℝ) (a t : ℝ) : ℝ≥0∞ :=
  ∑ i, (Ioo a (e i)).indicator (fun _ => (1 : ℝ≥0∞)) t

theorem integral_of_threshold_count (μ : Measure ℝ) (e : ι → ℝ) (a : ℝ)
    (hm : ∀ i, MeasurableSet (Ioo a (e i))) :
    (∫⁻ t, thresholdCount e a t ∂μ) = ∑ i, μ (Ioo a (e i)) := by
  unfold thresholdCount
  rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hm i))]
  apply Finset.sum_congr rfl
  intro i _
  simp [lintegral_indicator_const (hm i)]

/-- Nonnegative layer-cake form, parameterized by the open-interval volume law.
In particular split-spectrum zero atoms cause no error. -/
theorem integral_eq_sum_positive_parts (μ : Measure ℝ) (e : ι → ℝ) (a : ℝ)
    (hm : ∀ i, MeasurableSet (Ioo a (e i)))
    (hvol : ∀ i, μ (Ioo a (e i)) = ENNReal.ofReal (e i - a)) :
    (∫⁻ t, thresholdCount e a t ∂μ) = ∑ i, ENNReal.ofReal (max 0 (e i - a)) := by
  rw [integral_of_threshold_count μ e a hm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hvol i]
  by_cases h : 0 ≤ e i - a
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.ofReal_zero]

#print axioms integral_of_threshold_count
#print axioms integral_eq_sum_positive_parts
end PlatypusLayerCakeIntegral
