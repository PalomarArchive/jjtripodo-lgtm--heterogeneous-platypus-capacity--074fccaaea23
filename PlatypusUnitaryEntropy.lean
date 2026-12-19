module
public import PlatypusGibbsDensity

@[expose] public section
namespace PlatypusUnitaryEntropy
open Matrix PlatypusMatrixLogWeights PlatypusDiagonalFunctional PlatypusSpectralComposition
open PlatypusTraceExpVariational
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_of_form {C U : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (p : ι → ℝ) (g : ℝ → ℝ) (he : C = U*rd p*Uᴴ)
    (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) :
    spectralMatrix hC g = U*rd (g ∘ p)*Uᴴ := by
  let V : Matrix ι ι ℂ := hC.eigenvectorUnitary
  let q := hC.eigenvalues
  let W := Uᴴ*V
  have hv : Vᴴ*V=1 := star_left hC
  have hv' : V*Vᴴ=1 := star_right hC
  have hf : U*rd p*Uᴴ = V*rd q*Vᴴ :=
    he.symm.trans ((spectralMatrix_id hC).symm.trans (form_eq hC id))
  have hw : rd p*W=W*rd q := by
    have hh := congrArg (fun X => Uᴴ*X*V) hf
    change Uᴴ*(U*rd p*Uᴴ)*V = Uᴴ*(V*rd q*Vᴴ)*V at hh
    simp only [←mul_assoc,hu,one_mul] at hh
    rw [mul_assoc (Uᴴ*V*rd q),hv,mul_one] at hh
    simpa only [W,mul_assoc] using hh
  have hg := rd_transfer p q W g hw
  have hh := congrArg (fun X => U*X*Vᴴ) hg
  change U*(rd (g ∘ p)*(Uᴴ*V))*Vᴴ = U*((Uᴴ*V)*rd (g ∘ q))*Vᴴ at hh
  simp only [← mul_assoc,hu', one_mul] at hh
  rw [mul_assoc (U*rd (g ∘ p)*Uᴴ), hv', mul_one] at hh
  exact (form_eq hC g).trans hh.symm

theorem spectral_conjugation {C U : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (hUC : (U*C*Uᴴ).IsHermitian) (g : ℝ → ℝ) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) :
    spectralMatrix hUC g = U*spectralMatrix hC g*Uᴴ := by
  let V : Matrix ι ι ℂ := hC.eigenvectorUnitary
  have hv : Vᴴ*V=1 := star_left hC
  have hv' : V*Vᴴ=1 := star_right hC
  have he : U*C*Uᴴ = (U*V)*rd hC.eigenvalues*(U*V)ᴴ := by
    conv_lhs => rw [← spectralMatrix_id hC, form_eq hC id]
    simp only [conjTranspose_mul, mul_assoc]
    rfl
  rw [spectral_of_form hUC _ g he, form_eq hC g]
  · simp only [V,conjTranspose_mul,mul_assoc]
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc Uᴴ U,hu,one_mul,hv]
  · rw [conjTranspose_mul, mul_assoc,← mul_assoc V Vᴴ,hv',one_mul,hu']

theorem trace_conjugation (C U : Matrix ι ι ℂ) (hu : Uᴴ*U=1) :
    (U*C*Uᴴ).trace = C.trace := by
  rw [Matrix.trace_mul_comm,← mul_assoc,hu,one_mul]

theorem trace_exp_unitary {C U : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (hUC : (U*C*Uᴴ).IsHermitian) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) :
    (matExp hUC).trace = (matExp hC).trace := by
  unfold matExp
  rw [spectral_conjugation hC hUC _ hu hu', trace_conjugation _ _ hu]

theorem entropy_unitary {C U : Matrix ι ι ℂ} (hC : C.IsHermitian)
    (hUC : (U*C*Uᴴ).IsHermitian) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) :
    matEntropy hUC = matEntropy hC := by
  unfold matEntropy
  rw [spectral_conjugation hC hUC _ hu hu']
  have he : U*C*Uᴴ*(U*spectralMatrix hC Real.log*Uᴴ) =
      U*(C*spectralMatrix hC Real.log)*Uᴴ := by
    simp only [mul_assoc]
    rw [← mul_assoc Uᴴ U,hu,one_mul]
  rw [he,trace_conjugation _ _ hu]

#print axioms spectral_conjugation
#print axioms entropy_unitary
end PlatypusUnitaryEntropy
