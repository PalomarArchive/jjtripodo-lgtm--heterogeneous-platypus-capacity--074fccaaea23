module
public import PlatypusTestingCurve
public import PlatypusSpectralMeasure
public import PlatypusMidpointProfile

/-! Uniform compact interpolation error for the normalized testing curve.
The quarter-mesh constant uses monotonicity and the unit secant bound. -/
@[expose] public section
namespace PlatypusTestingGridError
open Set PlatypusTestingCurve
open scoped ComplexOrder

theorem chord_error_shape {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ s*(1-s)*(y-x) := by
  dsimp only
  let t := (1-s)*x+s*y
  have hs₀ : 0 ≤ s := hs.1
  have hs₁ : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hxt : x ≤ t := by
    dsimp only [t]
    nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hxy)]
  have hty : t ≤ y := by
    dsimp only [t]
    nlinarith [mul_nonneg hs₁ (sub_nonneg.mpr hxy)]
  change h t ≤ (1-s)*h x+s*h y ∧
    (1-s)*h x+s*h y - h t ≤ s*(1-s)*(y-x)
  constructor
  · have aux := (curve_convex hc).2 (mem_univ x) (mem_univ y) hs₁ hs₀
      (show 1-s+s=1 by ring)
    simpa only [smul_eq_mul, t] using aux
  · have hz₁ := mul_nonneg hs₁ (curve_secant hc ha hxt).1
    have hz₂ := mul_le_mul_of_nonneg_left (curve_secant hc ha hty).2 hs₀
    have hrewrite : s*(y-t) = (s*(1-s))*(y-x) := by dsimp only [t]; ring
    rw [← hrewrite]
    linarith

theorem chord_error {T : Type*} {a b : T → ℝ} {h : ℝ → ℝ}
    (hc : IsCurve a b h) (ha : ∀ q, a q ∈ Icc (0:ℝ) 1)
    {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 := by
  dsimp only
  have hz := chord_error_shape hc ha hxy hs
  dsimp only at hz
  have h₀ : s*(1-s) ≤ 1/4 := by nlinarith [sq_nonneg (s-1/2)]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sub_nonneg.mpr hxy)
  exact ⟨hz.1, hz.2.trans (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using h₁)⟩

theorem density_chord_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusHermitianTesting.curve hA.isHermitian hB
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 :=
  chord_error (PlatypusHermitianTesting.curve_isGreatest hA.isHermitian hB)
    (fun q => PlatypusSpectralMeasure.state_test_probability hA htr q.prop) hxy hs

private theorem positiveTrace_eq_of_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℂ} (he : M = N) (hM : M.IsHermitian) (hN : N.IsHermitian) :
    PlatypusHockeyScaling.positiveTrace hM = PlatypusHockeyScaling.positiveTrace hN := by
  subst N
  rfl

theorem curve_eq_reverse_profile {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    PlatypusHermitianTesting.curve hB hA.neg t =
      PlatypusMidpointProfile.profile hA hB (-t) := by
  unfold PlatypusHermitianTesting.curve PlatypusMidpointProfile.profile
  change PlatypusHockeyScaling.positiveTrace _ = PlatypusHockeyScaling.positiveTrace _
  apply positiveTrace_eq_of_matrix_eq
  push_cast
  rw [neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]
  simp only [neg_neg]

theorem profile_chord_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ (y-x)/4 := by
  dsimp only
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hz := density_chord_error hB hA.neg htr (x := -y) (y := -x) (s := 1-s)
    (neg_le_neg hxy) hs'
  dsimp only at hz
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  have ht : -((1-(1-s))*(-y)+(1-s)*(-x)) = (1-s)*x+s*y := by ring
  rw [ht, show 1-(1-s)=s by ring] at hz
  constructor <;> linarith [hz.1, hz.2]

theorem profile_chord_error_shape {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {x y s : ℝ} (hxy : x ≤ y) (hs : s ∈ Icc (0:ℝ) 1) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let t := (1-s)*x+s*y
    let v := (1-s)*h x+s*h y
    h t ≤ v ∧ v - h t ≤ s*(1-s)*(y-x) := by
  dsimp only
  have hs' : 1-s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hz := chord_error_shape (PlatypusHermitianTesting.curve_isGreatest hB.isHermitian hA.neg)
    (fun q => PlatypusSpectralMeasure.state_test_probability hB htr q.prop)
    (x := -y) (y := -x) (s := 1-s)
    (neg_le_neg hxy) hs'
  dsimp only at hz
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  have ht : -((1-(1-s))*(-y)+(1-s)*(-x)) = (1-s)*x+s*y := by ring
  rw [ht, show 1-(1-s)=s by ring] at hz
  constructor
  · linarith [hz.1]
  · calc
      _ ≤ (1-s)*s*(-x- -y) := by linarith [hz.2]
      _ = _ := by ring

/-- At the singular first cell, dividing the interpolation error by
the integration variable still leaves a uniformly bounded error. -/
theorem profile_first_weighted_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (htw : t ≤ w) :
    let h := PlatypusMidpointProfile.profile hA hB.isHermitian
    let v := (1-t/w)*h 0+(t/w)*h w
    0 ≤ (v-h t)/t ∧ (v-h t)/t ≤ 1-t/w := by
  dsimp only
  have hs : t/w ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.le hw.le, (div_le_iff₀ hw).2 (by simpa using htw)⟩
  have he := div_mul_cancel₀ t hw.ne'
  have z := profile_chord_error_shape hA hB htr (x := 0) (y := w) hw.le hs
  dsimp only at z
  simp only [mul_zero, zero_add, sub_zero, he] at z
  refine ⟨div_nonneg (sub_nonneg.mpr z.1) ht.le, (div_le_iff₀ ht).mpr ?_⟩
  refine z.2.trans_eq ?_
  calc
    t/w*(1-t/w)*w = (1-t/w)*(t/w*w) := by ring
    _ = _ := by rw [he]

#print axioms chord_error
#print axioms density_chord_error
#print axioms profile_chord_error
#print axioms profile_chord_error_shape
#print axioms profile_first_weighted_error
end PlatypusTestingGridError
