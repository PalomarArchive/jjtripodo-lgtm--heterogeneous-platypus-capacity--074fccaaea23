module
public import PlatypusInertiaHermitian

@[expose] public section
namespace PlatypusInertiaLayerCake
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open Set MeasureTheory
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem shifted_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    (A - (t : ℂ) • 1).IsHermitian := by
  exact hA.sub (Matrix.isHermitian_one.smul (by change star (t : ℂ) = _; simp))

theorem shifted_inertia {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (t : ℝ) :
    Nat.card (Pos (shifted_hermitian hA t).eigenvalues) =
      Nat.card (Pos (fun i => hA.eigenvalues i - t)) := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let D' : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((hA.eigenvalues i - t : ℝ) : ℂ))
  have hAd : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  have hUU : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hDD : D' = D - (t : ℂ) • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [D', D]
    · simp [D', D, hij]
  have hshift : A - (t : ℂ) • 1 = U * D' * Uᴴ := by
    rw [hDD, mul_sub, sub_mul, ← hAd, Matrix.mul_smul, mul_one, Matrix.smul_mul, hUU]
  let H := shifted_hermitian hA t
  let E := (coordinates H).symm.trans (coordinates hA)
  apply positive_card_eq_of_equiv E
  intro x
  let y := (coordinates H).symm x
  change form (fun i => hA.eigenvalues i - t) (Uᴴ *ᵥ y) = form H.eigenvalues x
  calc
    _ = (quad D' (Uᴴ *ᵥ y)).re := (quad_diagonal _ _).symm
    _ = (quad ((Uᴴ)ᴴ * D' * Uᴴ) y).re := congrArg Complex.re (quad_sandwich D' Uᴴ y).symm
    _ = (quad (A - (t : ℂ) • 1) y).re := by rw [Matrix.conjTranspose_conjTranspose, ← hshift]
    _ = _ := by rw [← form_coordinates H]; simp [y]

omit [DecidableEq ι] in
theorem threshold_eq_card (e : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    PlatypusLayerCakeIntegral.thresholdCount e 0 t =
      (Nat.card (Pos (fun i => e i - t)) : ℝ≥0∞) := by
  classical
  unfold PlatypusLayerCakeIntegral.thresholdCount
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  simp [Set.indicator, ht, sub_pos]

/-- Girardi's second layer-cake lemma: integrate the actual inertia of
the shifted matrices, rather than imposing a chosen eigenvalue labeling. -/
theorem shifted_inertia_lintegral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (∫⁻ t : ℝ, if 0 < t then (Nat.card (Pos (shifted_hermitian hA t).eigenvalues) : ℝ≥0∞)
      else 0) = ENNReal.ofReal (PlatypusTestingCurve.posTrace hA.eigenvalues) := by
  have h := PlatypusSpectralMeasure.threshold_lintegral hA.eigenvalues 0
  have heq : (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (shifted_hermitian hA t).eigenvalues) : ℝ≥0∞) else 0) =
      PlatypusLayerCakeIntegral.thresholdCount hA.eigenvalues 0 := by
    funext t
    by_cases ht : 0 < t
    · rw [ite_eq_left ht, shifted_inertia, threshold_eq_card _ ht]
    · simp [ht, PlatypusLayerCakeIntegral.thresholdCount, Set.indicator]
  rw [heq, h]
  unfold PlatypusLayerCakeFinite.shifted
  simp only [sub_zero]

#print axioms shifted_inertia
#print axioms shifted_inertia_lintegral
end PlatypusInertiaLayerCake
