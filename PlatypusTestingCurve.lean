module
public import PlatypusEntropyJensenFinite
public import Mathlib.Data.Fintype.BigOperators

/-! Exact spectral-coordinate variational step and a testing-curve API.
The finite coordinate maximum is unconditional. The curve API takes the
existence of maximizing tests as an explicit input. -/
@[expose] public section
namespace PlatypusTestingCurve
open Set
open scoped BigOperators

noncomputable def posTrace {ι : Type*} [Fintype ι] (eigen : ι → ℝ) :=
  ∑ i, max 0 (eigen i)

theorem mul_le_positive (l w : ℝ) (hw : w ∈ Icc (0:ℝ) 1) :
    l * w ≤ max 0 l := by
  by_cases h : 0 ≤ l
  · rw [max_eq_right h]
    simpa using mul_le_mul_of_nonneg_left hw.2 h
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) hw.1).trans (le_max_left ..)

/-- Maximizing over diagonal entries in [0,1] gives the positive-part trace.
The maximizing diagonal is the projector onto the positive coordinates. -/
theorem posTrace_isGreatest {ι : Type*} [Fintype ι] (eigen : ι → ℝ) :
    IsGreatest
      { z : ℝ | ∃ w : ι → ℝ, (∀ i, w i ∈ Icc (0:ℝ) 1) ∧ z = ∑ i, eigen i * w i }
      (posTrace eigen) := by
  classical
  constructor
  · refine ⟨fun i => if 0 ≤ eigen i then 1 else 0, ?_, ?_⟩
    · intro i
      change (if 0 ≤ eigen i then (1:ℝ) else 0) ∈ Icc 0 1
      split <;> norm_num
    · unfold posTrace
      apply Finset.sum_congr rfl
      intro i _
      change max 0 (eigen i) = eigen i * (if 0 ≤ eigen i then 1 else 0)
      split_ifs with h
      · simp [max_eq_right h]
      · simp [max_eq_left (le_of_not_ge h)]
  · rintro z ⟨w, hw, rfl⟩
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_positive _ _ (hw i)

/-- h(t) is the maximum of t times the first test acceptance probability
minus the second acceptance probability. -/
def IsCurve {T : Type*} (a b : T → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, IsGreatest {z : ℝ | ∃ q : T, z = t * a q - b q} (h t)

theorem curve_test_le {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (t : ℝ) (q : T) :
    t * a q - b q ≤ h t :=
  (hc t).2 ⟨q, rfl⟩

theorem curve_convex {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) : ConvexOn ℝ univ h := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [smul_eq_mul]
  obtain ⟨q, hq⟩ := (hc (r * x + s * y)).1
  rw [hq]
  have h₁ := mul_le_mul_of_nonneg_left (curve_test_le hc x q) hr
  have h₂ := mul_le_mul_of_nonneg_left (curve_test_le hc y q) hs
  nlinarith [congrArg (fun z : ℝ => z * b q) hrs]

/-- All nonnegative secant slopes are at most one for probability tests. -/
theorem curve_secant {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y : ℝ} (hxy : x ≤ y) : 0 ≤ h y - h x ∧ h y - h x ≤ y - x := by
  obtain ⟨qx, hx⟩ := (hc x).1
  obtain ⟨qy, hy⟩ := (hc y).1
  constructor
  · have z := curve_test_le hc y qx
    have p := mul_nonneg (sub_nonneg.mpr hxy) (ha qx).1
    nlinarith
  · have z := curve_test_le hc x qy
    have p := mul_le_mul_of_nonneg_left (ha qy).2 (sub_nonneg.mpr hxy)
    nlinarith

#print axioms posTrace_isGreatest
#print axioms curve_convex
#print axioms curve_secant
end PlatypusTestingCurve
