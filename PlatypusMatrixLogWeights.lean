module
public import PlatypusFrenkelFibers
public import PlatypusScalarResolvent

@[expose] public section
namespace PlatypusMatrixLogWeights
open Matrix PlatypusSpectralEffects PlatypusUnitaryTesting PlatypusInertiaHermitian
open scoped BigOperators ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def spectralMatrix {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    Matrix ι ι ℂ :=
  expansion hC.eigenvectorUnitary (fun i => f (hC.eigenvalues i))

noncomputable def spectralWeight (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) (i : ι) : ℝ :=
  (quad A (Col hC.eigenvectorUnitary i)).re

omit [DecidableEq ι] in
theorem pairing_trace (H A : Matrix ι ι ℂ) : pairing H A = (H * A).trace.re := rfl

theorem trace_spectralMatrix (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.IsHermitian) (f : ℝ → ℝ) :
    (A * spectralMatrix hC f).trace.re =
      ∑ i, f (hC.eigenvalues i) * spectralWeight A hC i := by
  rw [Matrix.trace_mul_comm, ← pairing_trace]
  exact projector_pairing (fun i => f (hC.eigenvalues i))
    (Col hC.eigenvectorUnitary) A

theorem spectralWeight_nonneg {A C : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hC : C.IsHermitian) (i : ι) : 0 ≤ spectralWeight A hC i :=
  PlatypusFrenkelMajorant.quad_nonneg_psd hA _

theorem spectralMatrix_id {C : Matrix ι ι ℂ} (hC : C.IsHermitian) :
    spectralMatrix hC id = C := by
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  simpa only [id_eq, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hC.spectral_theorem.symm

theorem spectralMatrix_const {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (s : ℝ) :
    spectralMatrix hC (fun _ => s) = (s : ℂ) • 1 := by
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  have hDiag : Matrix.diagonal (fun _ : ι => (s : ℂ)) = (s : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  have hU := Unitary.coe_mul_star_self hC.eigenvectorUnitary
  rw [Unitary.coe_star, Matrix.star_eq_conjTranspose] at hU
  rw [hDiag, Matrix.mul_smul, mul_one, Matrix.smul_mul, hU]

theorem spectralMatrix_add {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f g : ℝ → ℝ) :
    spectralMatrix hC (fun x => f x + g x) = spectralMatrix hC f + spectralMatrix hC g := by
  ext i j
  simp only [spectralMatrix, expansion, Matrix.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem spectralMatrix_mul {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (f g : ℝ → ℝ) :
    spectralMatrix hC f * spectralMatrix hC g = spectralMatrix hC (fun x => f x * g x) := by
  let U : Matrix ι ι ℂ := hC.eigenvectorUnitary
  let D (l : ℝ → ℝ) : Matrix ι ι ℂ := Matrix.diagonal (fun i => (l (hC.eigenvalues i) : ℂ))
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have he (l : ℝ → ℝ) : spectralMatrix hC l = U * D l * Uᴴ :=
    expansion_eq_conjugate U _
  simp only [he]
  calc
    _ = U * (D f * (Uᴴ * U) * D g) * Uᴴ := by simp only [mul_assoc]
    _ = _ := by simp [D, hU, ← Complex.ofReal_mul]

theorem shifted_inverse {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (s : ℝ)
    (hn : ∀ i, hC.eigenvalues i + s ≠ 0) :
    (C + (s : ℂ) • 1)⁻¹ = spectralMatrix hC (fun x => (x+s)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have hs : C + (s : ℂ) • 1 = spectralMatrix hC (fun x => x+s) := by
    change C + (s : ℂ) • 1 = spectralMatrix hC (fun x => id x + s)
    rw [spectralMatrix_add hC id (fun _ => s), spectralMatrix_id, spectralMatrix_const]
  rw [hs, spectralMatrix_mul]
  have he : spectralMatrix hC (fun x => (x + s) * (x + s)⁻¹) =
      spectralMatrix hC (fun _ => 1) := by
    unfold spectralMatrix
    congr 1
    funext i
    exact mul_inv_cancel₀ (hn i)
  rw [he, spectralMatrix_const]
  simp

theorem spectralWeight_self_eq {C : Matrix ι ι ℂ} (hC : C.IsHermitian) (i : ι) :
    spectralWeight C hC i = hC.eigenvalues i := by
  let U : Matrix ι ι ℂ := hC.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have ho := cols_of_adjoint_mul U hU
  have h : (quad (spectralMatrix hC id) (Col U i)).re = hC.eigenvalues i := by
    unfold spectralMatrix expansion
    change (quad (fun j k => ∑ l, (hC.eigenvalues l : ℂ) * Col U l j * star (Col U l k))
      (Col U i)).re = hC.eigenvalues i
    rw [quad_of_weighted_projectors, Finset.sum_eq_single i]
    · simp [ho i i]
    · intro j _ hji
      simp [ho j i, hji]
    · simp
  rw [spectralMatrix_id hC] at h
  exact h

#print axioms spectralWeight_self_eq
#print axioms trace_spectralMatrix
#print axioms spectralWeight_nonneg
#print axioms shifted_inverse
end PlatypusMatrixLogWeights
