module

public import PlatypusBalancedBins
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open scoped BigOperators
namespace PlatypusMarkLaw
open PlatypusBalancedBins
variable {ι : Type*} [DecidableEq ι]

theorem mark_weight_mass (p : ℝ) (x : Finset ι) (s : ℕ) :
    (∑ z ∈ x.powersetCard s, markLikelihood p x.card z x) =
      (x.card.choose s : ℝ) * p^(x.card-s) * (1-p)^s := by
  calc
    _ = ∑ z ∈ x.powersetCard s, p^(x.card-s) * (1-p)^s := by
      apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨h, hsize⟩ := Finset.mem_powersetCard.mp hz
      simp [markLikelihood, h, hsize]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring

theorem mark_weight_law_independent_input (p : ℝ) (t s : ℕ)
    (x y : Finset ι) (hx : x.card = t) (hy : y.card = t) :
    (∑ z ∈ x.powersetCard s, markLikelihood p t z x) =
      ∑ z ∈ y.powersetCard s, markLikelihood p t z y := by
  conv_lhs => rw [← hx, mark_weight_mass, hx]
  conv_rhs => rw [← hy, mark_weight_mass, hy]

#print axioms mark_weight_mass
#print axioms mark_weight_law_independent_input


/-- Distribution of the mark Hamming weight on a word of type t. -/
noncomputable def pmf (t : ℕ) (q : ℝ) (s : ℕ) : ℝ :=
  (t.choose s : ℝ) * q^s * (1-q)^(t-s)

theorem mark_weight_eq_pmf (p : ℝ) (x : Finset ι) (s : ℕ) :
    (∑ z ∈ x.powersetCard s, markLikelihood p x.card z x) = pmf x.card (1-p) s := by
  rw [mark_weight_mass]
  unfold pmf
  rw [sub_sub_cancel]
  ring

theorem pmf_sum (t : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (t+1), pmf t q j = 1 := by
  have h := add_pow q (1-q) t
  rw [add_sub_cancel] at h
  calc
    _ = (q+(1-q))^t := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold pmf
      ring
    _ = _ := by ring

theorem pmf_step (t j : ℕ) (q : ℝ) :
    ((j : ℝ)+1) * pmf (t+1) q (j+1) = ((t : ℝ)+1)*q*pmf t q j := by
  have h : ((t:ℝ)+1)*(t.choose j : ℝ) = ((t+1).choose (j+1) : ℝ)*((j:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq t j
  unfold pmf
  rw [Nat.add_sub_add_right, pow_succ]
  calc
    _ = (((t+1).choose (j+1):ℝ)*((j:ℝ)+1)) * (q * (q^j*(1-q)^(t-j))) := by ring
    _ = _ := by rw [← h]; ring

theorem pmf_first (t : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (t+1), (j : ℝ)*pmf t q j = (t : ℝ)*q := by
  cases t with
  | zero => simp [pmf]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, pmf_step]
    rw [← Finset.mul_sum, pmf_sum, mul_one]

theorem pmf_second_falling (t : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (t+1), ((j : ℝ)-1)*(j : ℝ)*pmf t q j =
      ((t : ℝ)-1)*(t : ℝ)*q^2 := by
  cases t with
  | zero => simp [pmf]
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    simp only [add_sub_cancel_right, mul_assoc, pmf_step]
    have hmul : ∀ (j : ℕ), (j : ℝ)*(((n : ℝ)+1)*(q*pmf n q j)) =
        (((n : ℝ)+1)*q)*((j : ℝ)*pmf n q j) := by intro; ring
    simp_rw [hmul]
    rw [← Finset.mul_sum, pmf_first]
    ring

theorem pmf_variance (t : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (t+1), ((j : ℝ)-(t : ℝ)*q)^2 * pmf t q j =
      (t : ℝ)*q*(1-q) := by
  have h (j : ℕ) :
      ((j : ℝ)-(t : ℝ)*q)^2 * pmf t q j =
        ((j : ℝ)-1)*(j : ℝ)*pmf t q j +
          (1-2*(t : ℝ)*q)*((j : ℝ)*pmf t q j) + ((t:ℝ)*q)^2*pmf t q j := by ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, pmf_second_falling, pmf_first, pmf_sum]
  ring

#print axioms mark_weight_eq_pmf
#print axioms pmf_first
#print axioms pmf_variance

theorem pmf_nonneg (t : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s : ℕ) :
    0 ≤ pmf t q s := by
  have hn : 0 ≤ 1-q := sub_nonneg.mpr hq'
  unfold pmf
  positivity

/-- Elementary one-shot Chebyshev bound for the actual mark-weight law. -/
theorem pmf_atypical_le (t : ℕ) (q a : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : 0 < a) :
    (∑ j ∈ (Finset.range (t+1)).filter (fun j : ℕ => a ≤ |(j:ℝ)-(t:ℝ)*q|), pmf t q j) ≤
      (t : ℝ)*q*(1-q)/a^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  rw [← pmf_variance t q, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ (Finset.range (t+1)).filter (fun j : ℕ => a ≤ |(j:ℝ)-(t:ℝ)*q|),
      ((j : ℝ)-(t : ℝ)*q)^2 * pmf t q j := by
        refine Finset.sum_le_sum fun i hi => ?_
        have h := (Finset.mem_filter.mp hi).2
        have hs : a^2 ≤ ((i:ℝ)-(t:ℝ)*q)^2 := by
          rw [← sq_abs ((i:ℝ)-(t:ℝ)*q)]
          exact pow_le_pow_left₀ ha.le h 2
        rw [mul_comm (pmf t q i)]
        exact mul_le_mul_of_nonneg_right hs (pmf_nonneg t q hq hq' i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
      mul_nonneg (sq_nonneg _) (pmf_nonneg t q hq hq' j)

#print axioms pmf_atypical_le
end PlatypusMarkLaw
