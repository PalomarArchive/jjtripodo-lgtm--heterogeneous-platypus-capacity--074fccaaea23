module

public import PlatypusOperationalEncoderConverse

@[expose] public section

/-! The operational converse's coordinate score is precisely the Bell
overlap obtained by applying the actual lifted encoder, isometry,
partial trace, and lifted decoder to a maximally entangled input. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset PlatypusChannel
open scoped ComplexOrder Kronecker
variable {ι κ γ α β : Type*} [Fintype ι] [Fintype κ] [Fintype γ] [Fintype α] [Fintype β]
    [DecidableEq ι] [DecidableEq κ]

omit [Fintype β] in
theorem tensor_Bell_left_apply (W : Matrix β κ ℂ) (i : κ) (x : β) (z : κ × κ) :
    (((1 : Matrix κ κ ℂ) ⊗ₖ W) * bellEffect : Matrix (κ × β) (κ × κ) ℂ) (i,x) z =
      if z.1=z.2 then W x i * (Fintype.card κ : ℂ)⁻¹ else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases H : z.1=z.2
  · simp only [kroneckerMap_apply,Matrix.one_apply,bellEffect,H,and_true,ite_true]
    have h (j : κ) :
        (∑ k : κ, (if i=j then 1 else 0 : ℂ) * W x k *
          (if j=k then (Fintype.card κ : ℂ)⁻¹ else 0)) =
        if i=j then W x j * (Fintype.card κ : ℂ)⁻¹ else 0 := by
      by_cases hij : i=j
      · simp [hij,mul_ite]
      · simp [hij]
    simp_rw [h]
    simp
  · simp [bellEffect,H]

omit [Fintype β] in
theorem tensor_Bell_conjugate_apply (W : Matrix β κ ℂ) (i j : κ) (x y : β) :
    (((1 : Matrix κ κ ℂ) ⊗ₖ W) * bellEffect * (((1 : Matrix κ κ ℂ) ⊗ₖ W)ᴴ) : Matrix (κ × β) (κ × β) ℂ) (i,x) (j,y) =
      (Fintype.card κ : ℂ)⁻¹ * (W x i * star (W y j)) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [tensor_Bell_left_apply,Matrix.conjTranspose_apply,kroneckerMap_apply,
    Matrix.one_apply,star_mul]
  have h (a : κ) :
      (∑ b : κ, (if a=b then W x i * (Fintype.card κ : ℂ)⁻¹ else 0) *
        (star (W y b) * star (if j=a then (1:ℂ) else 0))) =
      if j=a then W x i*(Fintype.card κ : ℂ)⁻¹ * star (W y a) else 0 := by
    by_cases H : j=a
    · simp [H,ite_mul]
    · simp [H]
  simp_rw [h]
  simp
  ring

noncomputable def traceEnvironment {B E : Type*} [Fintype E]
    (A : Matrix (κ × (B × E)) (κ × (B × E)) ℂ) : Matrix (κ × B) (κ × B) ℂ :=
  ∑ e : E, A.submatrix (fun q => (q.1,(q.2,e))) (fun q => (q.1,(q.2,e)))

omit [Fintype κ] [DecidableEq κ] in
theorem traceEnvironment_sum {B E : Type*} [Fintype E]
    (F : γ → Matrix (κ × (B × E)) (κ × (B × E)) ℂ) :
    traceEnvironment (∑ a, F a) = ∑ a, traceEnvironment (F a) := by
  ext i j
  simp only [traceEnvironment,Matrix.sum_apply,Matrix.submatrix_apply]
  exact Finset.sum_comm

theorem native_isometry_encoded_Bell (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    traceEnvironment
      (((1 : Matrix κ κ ℂ) ⊗ₖ physicalPureWord p ψ) * bellEffect *
        (((1 : Matrix κ κ ℂ) ⊗ₖ physicalPureWord p ψ)ᴴ)) =
      (Fintype.card κ : ℂ)⁻¹ • purePredecoderState p ψ := by
  ext a b
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  simp only [traceEnvironment,Matrix.sum_apply,Matrix.submatrix_apply,
    tensor_Bell_conjugate_apply]
  simp only [purePredecoderState,Matrix.smul_apply,smul_eq_mul,
    Matrix.mul_apply,Matrix.conjTranspose_apply,regroupedPureWord,Finset.mul_sum]

theorem encoderPredecoderMixture_is_native_Bell (p : ι → ℝ) (L : γ → Matrix (ι → A) κ ℂ) :
    let V := (1 : Matrix κ κ ℂ) ⊗ₖ isoMatrixHet p
    encoderPredecoderMixture p L =
      traceEnvironment (V * krausApply (liftedDecoder L) bellEffect * Vᴴ) := by
  dsimp only
  let V := (1 : Matrix κ κ ℂ) ⊗ₖ isoMatrixHet p
  let X (a : γ) : Matrix (κ × (ι → A)) (κ × κ) ℂ := liftedDecoder L a
  change _ = traceEnvironment (V * (∑ a, X a * bellEffect * (X a)ᴴ) * Vᴴ)
  rw [Matrix.mul_sum,Matrix.sum_mul,traceEnvironment_sum]
  unfold encoderPredecoderMixture
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← native_isometry_encoded_Bell]
  congr 1
  have hV : V * X a = (1 : Matrix κ κ ℂ) ⊗ₖ physicalPureWord p (L a) := by
    unfold V X liftedDecoder physicalPureWord
    rw [← mul_kronecker_mul,one_mul]
  rw [← hV,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem physicalBellCodeFidelity_is_native (p : ι → ℝ)
    (L : γ → Matrix (ι → A) κ ℂ) (D : α → Matrix κ (ι → B) ℂ) :
    let V := (1 : Matrix κ κ ℂ) ⊗ₖ isoMatrixHet p
    physicalBellCodeFidelity p L D =
      (krausApply (liftedDecoder D)
        (traceEnvironment (V*krausApply (liftedDecoder L) bellEffect*Vᴴ))*bellEffect).trace.re := by
  dsimp only
  unfold physicalBellCodeFidelity
  rw [encoderPredecoderMixture_is_native_Bell]

#print axioms encoderPredecoderMixture_is_native_Bell
#print axioms physicalBellCodeFidelity_is_native
end HeterogeneousPlatypus.OperationalConverse
