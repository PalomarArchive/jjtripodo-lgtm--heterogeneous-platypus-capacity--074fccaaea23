module
public import PlatypusOverlapDefect

@[expose] public section
namespace PlatypusSpectralComposition
open Matrix PlatypusMatrixLogWeights PlatypusDiagonalFunctional PlatypusUnitaryTesting
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem form_eq {C : Matrix ι ι ℂ} (h : C.IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix h f = (h.eigenvectorUnitary : Matrix ι ι ℂ) *
      rd (f ∘ h.eigenvalues) * (h.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ :=
  expansion_eq_conjugate _ _

theorem star_left {C : Matrix ι ι ℂ} (h : C.IsHermitian) :
    (h.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * h.eigenvectorUnitary = 1 := by
  simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using
    Unitary.coe_star_mul_self h.eigenvectorUnitary

theorem star_right {C : Matrix ι ι ℂ} (h : C.IsHermitian) :
    (h.eigenvectorUnitary : Matrix ι ι ℂ) * (h.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star,Matrix.star_eq_conjTranspose] using
    Unitary.coe_mul_star_self h.eigenvectorUnitary

omit [Fintype ι] in
theorem rd_hermitian (p : ι → ℝ) : (rd p).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  exact Complex.conj_ofReal _

theorem form_hermitian {C : Matrix ι ι ℂ} (h : C.IsHermitian) (f : ℝ → ℝ) :
    (spectralMatrix h f).IsHermitian := by
  rw [form_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,(rd_hermitian _).eq,
    mul_assoc]

theorem form_positive {C : Matrix ι ι ℂ} (h : C.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : (spectralMatrix h f).PosSemidef := by
  rw [form_eq]
  simpa only [conjTranspose_conjTranspose, Function.comp_def] using
    (rd_psd (fun i => hf (h.eigenvalues i))).conjTranspose_mul_mul_same
      (h.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

theorem rd_transfer (p q : ι → ℝ) (W : Matrix ι ι ℂ) (g : ℝ → ℝ)
    (he : rd p*W=W*rd q) : rd (g ∘ p)*W=W*rd (g ∘ q) := by
  ext i j
  have ht := congrArg (fun X : Matrix ι ι ℂ => X i j) he
  simp only [rd,diagonal_mul,mul_diagonal,Function.comp_apply] at ht ⊢
  by_cases hw : W i j=0
  · simp [hw]
  · have heq : p i=q j := Complex.ofReal_injective (mul_right_cancel₀ hw
      (by simpa only [mul_comm (W i j) _] using ht))
    rw [heq,mul_comm]

theorem spectral_comp {C : Matrix ι ι ℂ} (h : C.IsHermitian) (f g : ℝ → ℝ)
    (hf : (spectralMatrix h f).IsHermitian) :
    spectralMatrix hf g = spectralMatrix h (g ∘ f) := by
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hf.eigenvectorUnitary
  let p := f ∘ h.eigenvalues
  let q := hf.eigenvalues
  let W := Uᴴ*V
  have hu : Uᴴ * U = 1 := star_left h
  have hu' : U*Uᴴ=1 := star_right h
  have hv : Vᴴ*V=1 := star_left hf
  have hv' : V*Vᴴ=1 := star_right hf
  have hH : U*rd p*Uᴴ = V*rd q*Vᴴ := by
    calc
      _ = spectralMatrix h f := (form_eq h f).symm
      _ = spectralMatrix hf id := (spectralMatrix_id hf).symm
      _ = _ := form_eq hf id
  have hw : rd p*W=W*rd q := by
    have hh := congrArg (fun X => Uᴴ*X*V) hH
    change Uᴴ*(U*rd p*Uᴴ)*V = Uᴴ*(V*rd q*Vᴴ)*V at hh
    simp only [←mul_assoc,hu,one_mul] at hh
    rw [mul_assoc (Uᴴ*V*rd q),hv,mul_one] at hh
    simpa only [W,mul_assoc] using hh
  have hg := rd_transfer p q W g hw
  have hg' := congrArg (fun X => U*X*Vᴴ) hg
  change U*(rd (g ∘ p)*(Uᴴ*V))*Vᴴ = U*((Uᴴ*V)*rd (g ∘ q))*Vᴴ at hg'
  simp only [← mul_assoc,hu', one_mul] at hg'
  rw [mul_assoc (U*rd (g ∘ p)*Uᴴ), hv', mul_one] at hg'
  calc
    _ = V*rd (g ∘ q)*Vᴴ := form_eq hf g
    _ = U*rd (g ∘ p)*Uᴴ := hg'.symm
    _ = _ := (form_eq h (g ∘ f)).symm

#print axioms spectral_comp
#print axioms form_positive
end PlatypusSpectralComposition
