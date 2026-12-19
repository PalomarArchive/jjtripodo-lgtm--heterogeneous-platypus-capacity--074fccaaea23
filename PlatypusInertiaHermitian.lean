module
public import PlatypusInertiaDiagonal
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
namespace PlatypusInertiaHermitian
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_dot (A : Matrix ι ι ℂ) (x : ι → ℂ) :
    quad A x = (star x) ⬝ᵥ (A *ᵥ x) := by
  simp [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] in
theorem quad_sandwich (A S : Matrix ι ι ℂ) (x : ι → ℂ) :
    quad (Sᴴ * A * S) x = quad A (S *ᵥ x) := by
  rw [quad_dot, quad_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]

theorem quad_diagonal (e : ι → ℝ) (x : ι → ℂ) :
    (quad (Matrix.diagonal (fun i => (e i : ℂ))) x).re = form e x := by
  rw [quad_dot]
  unfold dotProduct form
  simp only [Matrix.mulVec_diagonal]
  change Complex.reAddGroupHom (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (((starRingEnd ℂ) (x i)) * ((e i : ℂ) * x i)).re = _
  rw [show ((starRingEnd ℂ) (x i)) * ((e i : ℂ) * x i) =
      (e i : ℂ) * (x i * (starRingEnd ℂ) (x i)) by ring, Complex.mul_conj]
  simp [Complex.mul_re]

noncomputable def vecEquiv (A B : Matrix ι ι ℂ) (hAB : A * B = 1) (hBA : B * A = 1) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  __ := A.mulVecLin
  invFun x := B *ᵥ x
  left_inv x := by change B *ᵥ (A *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  right_inv x := by change A *ᵥ (B *ᵥ x) = x; rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]

noncomputable def coordinates {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) :=
  vecEquiv (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ hA.eigenvectorUnitary
    (by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary)
    (by simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary)

theorem form_coordinates {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (x : ι → ℂ) :
    form hA.eigenvalues (coordinates hA x) = (quad A x).re := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  have hAd : A = U * D * Uᴴ := by
    simpa only [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.spectral_theorem
  calc
    _ = (quad D (Uᴴ *ᵥ x)).re := (quad_diagonal hA.eigenvalues _).symm
    _ = (quad ((Uᴴ)ᴴ * D * Uᴴ) x).re := congrArg Complex.re (quad_sandwich D Uᴴ x).symm
    _ = _ := by rw [Matrix.conjTranspose_conjTranspose, ← hAd]

/-- Hermitian congruence by an invertible complex matrix preserves the
number of strictly positive eigenvalues, even in the singular case. -/
theorem inertia_positive_card {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (S T : Matrix ι ι ℂ)
    (hST : S * T = 1) (hTS : T * S = 1) (hAB : A = Sᴴ * B * S) :
    Nat.card (Pos hA.eigenvalues) = Nat.card (Pos hB.eigenvalues) := by
  let E := (coordinates hA).symm.trans ((vecEquiv S T hST hTS).trans (coordinates hB))
  apply positive_card_eq_of_equiv E
  intro x
  let y := (coordinates hA).symm x
  change form hB.eigenvalues (coordinates hB (S *ᵥ y)) = form hA.eigenvalues x
  rw [form_coordinates, ← quad_sandwich, ← hAB, ← form_coordinates hA]
  simp [y]

/-- Pointwise quadratic-form order implies monotonicity of the positive
spectral count, even in the presence of a kernel. -/
theorem positive_card_mono {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : ∀ x, (quad A x).re ≤ (quad B x).re) :
    Nat.card (Pos hA.eigenvalues) ≤ Nat.card (Pos hB.eigenvalues) := by
  let E := (coordinates hA).symm.trans (coordinates hB)
  apply positive_card_le_of_form_le E.toLinearMap
  intro x
  let y := (coordinates hA).symm x
  change form hA.eigenvalues x ≤ form hB.eigenvalues (coordinates hB y)
  rw [form_coordinates hB]
  simpa [← form_coordinates hA y, y] using hAB y

#print axioms positive_card_mono
#print axioms quad_sandwich
#print axioms form_coordinates
#print axioms inertia_positive_card
end PlatypusInertiaHermitian
