module
public import PlatypusTestingCurve

@[expose] public section
namespace PlatypusLayerCakeFinite
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def shifted (e : ι → ℝ) (a : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (fun i => e i - a)

noncomputable def countAtLeast (e : ι → ℝ) (b : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => b ≤ e i).card

theorem shifted_antitone (e : ι → ℝ) : Antitone (shifted e) := by
  intro a b hab
  exact Finset.sum_le_sum fun i _ => max_le_max le_rfl (sub_le_sub_left hab _)

theorem shifted_vanishes (e : ι → ℝ) (b : ℝ) (h : ∀ i, e i ≤ b) : shifted e b = 0 := by
  unfold shifted PlatypusTestingCurve.posTrace
  simp only [max_eq_left (sub_nonpos.mpr (h _)), Finset.sum_const_zero]

/-- Exact layer length on one cell whose interior contains no eigenvalue.
The right endpoint counts; eigenvalues at the left endpoint contribute zero. -/
theorem cell (e : ι → ℝ) (a b : ℝ) (hab : a ≤ b)
    (h : ∀ i, e i ≤ a ∨ b ≤ e i) :
    shifted e a - shifted e b = (countAtLeast e b : ℝ) * (b - a) := by
  classical
  unfold shifted PlatypusTestingCurve.posTrace countAtLeast
  rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : b ≤ e i
  · rw [ite_eq_left hi, max_eq_right (sub_nonneg.mpr (hab.trans hi)),
      max_eq_right (sub_nonneg.mpr hi)]
    ring
  · have hail : e i ≤ a := (h i).resolve_right hi
    simp [hi, max_eq_left (sub_nonpos.mpr hail), max_eq_left (sub_nonpos.mpr (hail.trans hab))]

/-- Summing adjacent gaps in a spectral partition telescopes to the
positive spectrum sum with a flexible lower threshold. The endpoints
may repeat and a zero spectrum needs no nonempty-cell assumption. -/
theorem partition (e : ι → ℝ) (x : ℕ → ℝ) (n : ℕ)
    (hx : ∀ k < n, x k ≤ x (k+1))
    (hg : ∀ k < n, ∀ i, e i ≤ x k ∨ x (k+1) ≤ e i)
    (hend : ∀ i, e i ≤ x n) :
    shifted e (x 0) =
      ∑ k ∈ Finset.range n, (countAtLeast e (x (k+1)) : ℝ) * (x (k+1) - x k) := by
  have ht : ∀ m, m ≤ n →
    shifted e (x 0) - shifted e (x m) =
      ∑ k ∈ Finset.range m, (countAtLeast e (x (k+1)) : ℝ) * (x (k+1) - x k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_lt hm),
        ← cell e (x m) (x (m+1)) (hx m hm) (hg m hm)]
      ring
  simpa only [shifted_vanishes e (x n) hend, sub_zero] using ht n le_rfl

#print axioms shifted_antitone
#print axioms shifted_vanishes
#print axioms cell
#print axioms partition
end PlatypusLayerCakeFinite
