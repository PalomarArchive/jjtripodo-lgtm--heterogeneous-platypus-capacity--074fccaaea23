module
public import PlatypusSampledGrid

@[expose] public section
namespace PlatypusAffinityDeficiency
open Finset

/-- For a finite classical pair, its hockey-stick deficiency is the sum of
coordinatewise overlaps at threshold t. The first-only atom cancels. -/
theorem deficiency_eq_sum_min (P Q : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (t : ℝ) :
    1-(a+∑ i ∈ range n, max (P i-t*Q i) 0) =
      ∑ i ∈ range n, min (P i) (t*Q i) := by
  have he : ∀ i, P i-max (P i-t*Q i) 0=min (P i) (t*Q i) := by
    intro i
    by_cases h : P i ≤ t*Q i
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    · have h' := le_of_not_ge h
      rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
      ring
  rw [← hP, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => he i)

/-- A uniform bound independent of the number and weights of the atoms.
Multiplication by t^(-3/2) is consequently controlled at both tails. -/
theorem deficiency_bounds (P Q : ℕ → ℝ) (a : ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i)
    (hp : a+(∑ i ∈ range n, P i)=1) (hq : (∑ i ∈ range n, Q i)=1)
    {t : ℝ} (ht : 0 ≤ t) :
    let d := 1-(a+∑ i ∈ range n, max (P i-t*Q i) 0)
    0 ≤ d ∧ d ≤ min t 1 := by
  dsimp only
  rw [deficiency_eq_sum_min P Q a n hp t]
  refine ⟨sum_nonneg (fun i _ => le_min (hn i).1 (mul_nonneg ht (hn i).2)),le_min ?_ ?_⟩
  · calc
      _ ≤ ∑ i ∈ range n, t*Q i := sum_le_sum (fun i _ => min_le_right _ _)
      _ = t := by rw [← mul_sum,hq,mul_one]
  · calc
      _ ≤ ∑ i ∈ range n, P i := sum_le_sum (fun i _ => min_le_left _ _)
      _ ≤ 1 := by linarith

#print axioms deficiency_eq_sum_min
#print axioms deficiency_bounds
end PlatypusAffinityDeficiency
