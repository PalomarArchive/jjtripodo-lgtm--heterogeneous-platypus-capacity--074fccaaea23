module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import PlatypusBalancedBins

@[expose] public section

open scoped BigOperators
namespace PlatypusTypeCount

/-- Unnormalized binomial mass with mean k: all identities are in ℤ or ℕ. -/
def wt (n k i : ℕ) : ℕ :=
  n.choose i * k^i * (n-k)^(n-i)

theorem wt_step (n k i : ℕ) (hi : i < n) :
    wt n k (i+1) * ((i+1)*(n-k)) = wt n k i * ((n-i)*k) := by
  have he : n - i = (n - (i+1)) + 1 := by omega
  unfold wt
  rw [he, pow_succ k i, pow_succ (n-k) (n-(i+1))]
  calc
    _ = (n.choose (i+1) * (i+1)) * (k^i*k*(n-k)^(n - (i+1))*(n-k)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq, ← he]; ring

theorem weight_mono_step (n k i : ℕ) (hkn : k < n) (hik : i < k) :
    wt n k i ≤ wt n k (i+1) := by
  have hcoeff : (i+1)*(n-k) ≤ (n-i)*k := by
    have hn : i ≤ n := by omega
    have hk : k ≤ n := by omega
    have hi : i+1 ≤ k := by omega
    exact (Nat.mul_le_mul_right _ hi).trans (by rw [mul_comm k]; exact Nat.mul_le_mul_right _ (by omega))
    -- last comparison above is k*(n-k) ≤ (n-i)*k
  have hpos : 0 < (i+1)*(n-k) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [wt_step n k i (by omega)]
  exact Nat.mul_le_mul_left _ hcoeff

theorem weight_anti_step (n k i : ℕ) (hkn : k < n) (hik : k ≤ i) (hin : i < n) :
    wt n k (i+1) ≤ wt n k i := by
  have hcoeff : (n-i)*k ≤ (i+1)*(n-k) := by
    rw [mul_comm (n-i) k]
    exact (Nat.mul_le_mul_left _ (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  have hpos : 0 < (i+1)*(n-k) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [wt_step n k i hin]
  exact Nat.mul_le_mul_left _ hcoeff


theorem wt_le_mode (n k i : ℕ) (hk : k < n) (hi : i ≤ n) : wt n k i ≤ wt n k k := by
  by_cases hik : i ≤ k
  · exact Nat.decreasingInduction (motive := fun j _ => wt n k j ≤ wt n k k)
      (fun j hj ih => (weight_mono_step n k j hk hj).trans ih) le_rfl hik
  · have hki : k ≤ i := by omega
    exact Nat.le_induction (P := fun j _ => j ≤ n → wt n k j ≤ wt n k k)
      (fun _ => le_rfl)
      (fun j hj ih h => (weight_anti_step n k j hk hj (by omega)).trans (ih (by omega)))
      i hki hi

theorem wt_sum (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ Finset.range (n+1), wt n k i) = n^n := by
  have h := add_pow k (n-k) n
  rw [Nat.add_sub_of_le hk] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  unfold wt
  change n.choose i * k^i * (n-k)^(n-i) = k^i * (n-k)^(n-i) * n.choose i
  ring

/-- Elementary binomial type class lower bound, without logarithms or asymptotics.
It is valid at both ends of the type interval as well. -/
theorem binomial_type_count (n k : ℕ) (hk : k ≤ n) :
    n^n ≤ (n+1) * n.choose k * (k^k * (n-k)^(n-k)) := by
  by_cases hh : k = n
  · subst k
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one]
    exact Nat.le_mul_of_pos_left _ (by omega)
  rw [← wt_sum n k hk]
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), wt n k k := by
      exact Finset.sum_le_sum fun i hi => wt_le_mode n k i (by omega) (by
        have := Finset.mem_range.mp hi
        omega)
    _ = _ := by simp [wt]; ring

#print axioms binomial_type_count


/-- The logarithmic form of the exact elementary binary type-class estimate.
At n=0, Lean's total real division/log conventions agree with the trivial count. -/
theorem binomial_type_count_entropy (n k : ℕ) (hk : k ≤ n) :
    (n : ℝ) * Real.binEntropy ((k : ℝ) / n) ≤
      Real.log (n.choose k : ℝ) + Real.log ((n : ℝ)+1) := by
  have hlog : 0 ≤ Real.log ((n : ℝ)+1) := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg n))
  by_cases hk0 : k = 0
  · subst k
    simpa using hlog
  by_cases hkn : k = n
  · subst k
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hk0
    simpa [div_self hn'] using hlog
  let d : ℕ := n-k
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hdcast : (d : ℝ) = (n : ℝ)-k := by exact Nat.cast_sub hk
  have hdc : (1 : ℝ)-(k:ℝ)/n = (d:ℝ)/n := by
    rw [hdcast]
    field_simp
  have HH :
      (n : ℝ)^n ≤ ((n : ℝ)+1)*(n.choose k : ℝ)*((k : ℝ)^k * (d : ℝ)^d) := by
    exact_mod_cast binomial_type_count n k hk
  have Hlog := Real.log_le_log (pow_pos hnpos _) HH
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at Hlog
  simp only [Real.log_pow] at Hlog
  unfold Real.binEntropy
  rw [hdc, Real.log_inv, Real.log_inv, Real.log_div hkpos.ne' hnpos.ne',
    Real.log_div hdpos.ne' hnpos.ne']
  have haux :
      (n : ℝ) * ((k:ℝ)/n * -(Real.log k - Real.log n) + (d:ℝ)/n * -(Real.log d - Real.log n)) =
        (n : ℝ)*Real.log n - ((k:ℝ)*Real.log k + (d:ℝ)*Real.log d) := by
    rw [hdcast]
    field_simp
    rw [← hdcast]
    -- Collect the two probabilities into their total n.
    rw [hdcast]
    ring
  rw [haux]
  linarith

#print axioms binomial_type_count_entropy


/-- Log-support bound for the *untrimmed* conditional law of a binary marked
word with fixed type. The observation excludes marked coordinates and subtracts
exactly its observed weight from the remaining type. -/
theorem untrimmed_mark_support_entropy {ι : Type*} [DecidableEq ι]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (t : ℕ)
    (U z : Finset ι) (hzU : z ⊆ U) (hzt : z.card ≤ t) (htU : t ≤ U.card) :
    ((U.card-z.card : ℕ) : ℝ) *
      Real.binEntropy (((t-z.card : ℕ) : ℝ) / ((U.card-z.card : ℕ) : ℝ)) ≤
      Real.log (((U.powersetCard t).filter
        (fun x => PlatypusBalancedBins.markLikelihood p t z x ≠ 0)).card : ℝ) +
      Real.log (((U.card-z.card : ℕ) : ℝ)+1) := by
  classical
  rw [PlatypusBalancedBins.untrimmed_posterior_support_card p hp hp' t z U hzU hzt]
  exact binomial_type_count_entropy (U.card-z.card) (t-z.card) (by omega)

#print axioms untrimmed_mark_support_entropy

end PlatypusTypeCount
