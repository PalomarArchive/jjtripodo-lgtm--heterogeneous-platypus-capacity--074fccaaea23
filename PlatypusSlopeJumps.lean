module
public import PlatypusTestingGridError

/-! A finite profile's slope jumps give normalized classical weights.
Nothing here assumes that the original quantum profile is piecewise linear. -/
@[expose] public section
namespace PlatypusSlopeJumps
open Finset
open scoped BigOperators

theorem sum_difference (g : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (g (i+1)-g i)) = g n-g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem weighted_summation_by_parts (s x : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (s (i+1)-s i)*x i) =
      s n*x n-s 0*x 0-(∑ i ∈ range n, s (i+1)*(x (i+1)-x i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

noncomputable def q (s : ℕ → ℝ) (i : ℕ) : ℝ := s (i+1)-s i
noncomputable def p (s x : ℕ → ℝ) (i : ℕ) : ℝ := q s i*x i

theorem q_nonneg (s : ℕ → ℝ) (hs : Monotone s) (i : ℕ) : 0 ≤ q s i :=
  sub_nonneg.mpr (hs (Nat.le_succ i))

theorem q_total (s : ℕ → ℝ) {n : ℕ} (hs0 : s 0 = -1) (hsn : s n = 0) :
    (∑ i ∈ range n, q s i) = 1 := by
  unfold q
  rw [sum_difference, hs0, hsn]
  norm_num

theorem p_total_with_atom (s x h : ℕ → ℝ) {n : ℕ}
    (hx0 : x 0 = 0) (hsn : s n = 0) (hh0 : h 0 = 1)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    h n + ∑ i ∈ range n, p s x i = 1 := by
  unfold p q
  have ha : (∑ i ∈ range n, s (i+1)*(x (i+1)-x i)) =
      ∑ i ∈ range n, (h (i+1)-h i) := by
    apply sum_congr rfl
    intro i hi
    exact hstep i (mem_range.mp hi)
  rw [weighted_summation_by_parts, ha, sum_difference, hx0, hsn, hh0]
  ring

/-- Regrouping at any knot gives the original grid value. The additional atom
has first-state weight h(n) and second-state weight zero. -/
theorem grid_profile (s x h : ℕ → ℝ) {n j : ℕ} (hj : j ≤ n)
    (hx : Monotone x) (hsn : s n = 0)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    h n + ∑ i ∈ range n, q s i * max (x i-x j) 0 = h j := by
  let z : ℕ → ℝ := fun i => max (x i-x j) 0
  let g : ℕ → ℝ := fun i => if i ≤ j then h j else h i
  change h n + ∑ i ∈ range n, (s (i+1)-s i)*z i = h j
  have hz0 : z 0 = 0 := by
    dsimp only [z]
    exact max_eq_right (sub_nonpos.mpr (hx (Nat.zero_le j)))
  have hg0 : g 0 = h j := ite_eq_left (Nat.zero_le j)
  have hgn : g n = h n := by
    dsimp only [g]
    split_ifs with ha
    · rw [Nat.le_antisymm hj ha]
    · rfl
  have ha : (∑ i ∈ range n, s (i+1)*(z (i+1)-z i)) =
      ∑ i ∈ range n, (g (i+1)-g i) := by
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hj' : i < j
    · have h1 : i+1 ≤ j := hj'
      have h0 : i ≤ j := Nat.le_of_lt hj'
      have z1 : z (i+1) = 0 := max_eq_right (sub_nonpos.mpr (hx h1))
      have z0 : z i = 0 := max_eq_right (sub_nonpos.mpr (hx h0))
      simp [z1,z0,g,h1,h0]
    · have h0 : j ≤ i := Nat.le_of_not_gt hj'
      have h1 : j ≤ i+1 := h0.trans (Nat.le_succ i)
      have z0 : z i = x i-x j := max_eq_left (sub_nonneg.mpr (hx h0))
      have z1 : z (i+1) = x (i+1)-x j := max_eq_left (sub_nonneg.mpr (hx h1))
      have g0 : g i = h i := by
        dsimp only [g]
        split_ifs with hb
        · rw [Nat.le_antisymm h0 hb]
        · rfl
      have g1 : g (i+1) = h (i+1) := ite_eq_right (by omega)
      rw [z0,z1,g0,g1,show x (i+1)-x j-(x i-x j)=x (i+1)-x i by ring]
      exact hstep i hi'
  rw [weighted_summation_by_parts, ha, sum_difference, hsn, hz0, hgn, hg0]
  ring

/-- Nonnegative slope weights really are classical hockey sticks:
the first-state mass is q_i*x_i and the second-state mass is q_i. -/
theorem hockey_of_weight (s x : ℕ → ℝ) (hs : Monotone s) (i : ℕ) (t : ℝ) :
    max (p s x i-t*q s i) 0 = q s i*max (x i-t) 0 := by
  rw [p, show q s i*x i-t*q s i=q s i*(x i-t) by ring, mul_max_of_nonneg _ _ (q_nonneg s hs i), mul_zero]

theorem hinge_is_affine_on_cell (x : ℕ → ℝ) (hx : Monotone x)
    (i j : ℕ) {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    max (x i-((1-u)*x j+u*x (j+1))) 0 =
      (1-u)*max (x i-x j) 0+u*max (x i-x (j+1)) 0 := by
  have hv : 0 ≤ 1-u := sub_nonneg.mpr hu₁
  have hh := sub_nonneg.mpr (hx (Nat.le_succ j))
  have hl : x j ≤ (1-u)*x j+u*x (j+1) := by
    nlinarith [mul_nonneg hu₀ hh]
  have hr : (1-u)*x j+u*x (j+1) ≤ x (j+1) := by
    nlinarith [mul_nonneg hv hh]
  by_cases hi : i ≤ j
  · have h0 := hx hi
    have h1 := hx (hi.trans (Nat.le_succ j))
    rw [max_eq_right (sub_nonpos.mpr (h0.trans hl)), max_eq_right (sub_nonpos.mpr h0),
      max_eq_right (sub_nonpos.mpr h1)]
    ring
  · have h1 := hx (show j+1 ≤ i by omega)
    have h0 := (hx (Nat.le_succ j)).trans h1
    rw [max_eq_left (sub_nonneg.mpr (hr.trans h1)), max_eq_left (sub_nonneg.mpr h0),
      max_eq_left (sub_nonneg.mpr h1)]
    ring

theorem classical_chord (s x h : ℕ → ℝ) {n j : ℕ} (hj : j < n)
    (hs : Monotone s) (hx : Monotone x) (hsn : s n = 0)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i)
    {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    let t := (1-u)*x j+u*x (j+1)
    h n + ∑ i ∈ range n, max (p s x i-t*q s i) 0 =
      (1-u)*h j+u*h (j+1) := by
  dsimp only
  simp_rw [hockey_of_weight s x hs, hinge_is_affine_on_cell x hx _ j hu₀ hu₁]
  have he : (∑ i ∈ range n, q s i*((1-u)*max (x i-x j) 0+u*max (x i-x (j+1)) 0)) =
      (1-u)*(∑ i ∈ range n, q s i*max (x i-x j) 0) +
      u*(∑ i ∈ range n, q s i*max (x i-x (j+1)) 0) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  have h₀ := grid_profile s x h (Nat.le_of_lt hj) hx hsn hstep
  have h₁ := grid_profile s x h (show j+1≤n from hj) hx hsn hstep
  linear_combination (1-u)*h₀+u*h₁

/-- The finite pair is normalized and nonnegative, including the first-only
terminal atom. The same masses already realize each interpolation cell. -/
theorem classical_weights (s x h : ℕ → ℝ) {n : ℕ}
    (hs : Monotone s) (hx : Monotone x) (hx0 : x 0 = 0)
    (hs0 : s 0 = -1) (hsn : s n = 0) (hh0 : h 0 = 1) (hhn : 0 ≤ h n)
    (hstep : ∀ i < n, s (i+1)*(x (i+1)-x i) = h (i+1)-h i) :
    (∀ i, 0 ≤ p s x i ∧ 0 ≤ q s i) ∧
      (0 ≤ h n ∧ h n + ∑ i ∈ range n, p s x i = 1) ∧
      (∑ i ∈ range n, q s i) = 1 := by
  refine ⟨?_, ⟨hhn, p_total_with_atom s x h hx0 hsn hh0 hstep⟩, q_total s hs0 hsn⟩
  intro i
  have hi : 0 ≤ x i := by simpa only [hx0] using hx (Nat.zero_le i)
  exact ⟨mul_nonneg (q_nonneg s hs i) hi, q_nonneg s hs i⟩

#print axioms q_total
#print axioms p_total_with_atom
#print axioms grid_profile
#print axioms hockey_of_weight
#print axioms classical_chord
#print axioms classical_weights
end PlatypusSlopeJumps
