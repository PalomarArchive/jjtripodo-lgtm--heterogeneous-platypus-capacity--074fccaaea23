module

public import PlatypusOperationalConverseScalar
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Matrix of the projector onto the normalized maximally entangled vector,
in the standard paired code bases. No square root is needed for entries. -/
noncomputable def bellEffect : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (Fintype.card ι : ℂ)⁻¹ else 0

/-- The maximally mixed reference register tensor its partner's density. -/
noncomputable def bellReference (R : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a.1=b.1 then (Fintype.card ι:ℂ)⁻¹ * R a.2 b.2 else 0

omit [Nonempty ι] in
theorem bellEffect_hermitian : (bellEffect (ι := ι)).IsHermitian := by
  apply IsHermitian.ext
  intro a b
  unfold bellEffect
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2 <;> simp [ha,hb]

theorem bellEffect_idempotent : bellEffect (ι := ι) * bellEffect = bellEffect := by
  ext a b
  by_cases ha : a.1=a.2 <;> by_cases hb : b.1=b.2
  · rw [Matrix.mul_apply, Fintype.sum_prod_type]
    unfold bellEffect
    rw [ite_eq_left ⟨ha,hb⟩]
    simp only [ha,hb,true_and,and_true]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq,mem_univ,ite_true,Finset.sum_const,card_univ,nsmul_eq_mul]
    have hM : (Fintype.card ι : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0)
    field_simp [hM]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]
  · simp [bellEffect, Matrix.mul_apply, ha,hb]

theorem bellEffect_psd : (bellEffect (ι := ι)).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (bellEffect (ι := ι))
  rwa [bellEffect_hermitian.eq,bellEffect_idempotent] at h

theorem complement_bellEffect_psd : (1-bellEffect (ι := ι)).PosSemidef := by
  have he : (1-bellEffect (ι := ι)).IsHermitian := Matrix.isHermitian_one.sub bellEffect_hermitian
  have h := posSemidef_conjTranspose_mul_self (1-bellEffect (ι := ι))
  rw [he.eq,sub_mul,mul_sub,mul_sub,one_mul,mul_one,one_mul,bellEffect_idempotent,sub_self,sub_zero] at h
  exact h

omit [Nonempty ι] in
/-- Exact probability of the Bell projector under the product reference
`I/M⊗R`, independent of the eigenvalues or rank of R. -/
theorem bell_reference_success (R : Matrix ι ι ℂ) (hR : R.trace = 1) :
    ((bellReference R * bellEffect).trace).re = ((Fintype.card ι : ℝ)^2)⁻¹ := by
  have h : (bellReference R * bellEffect).trace =
      ((Fintype.card ι : ℂ)^2)⁻¹ * R.trace := by
    simp only [Matrix.trace,Matrix.diag_apply]
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · rw [Matrix.mul_apply,Fintype.sum_prod_type]
      simp only [bellReference,bellEffect,and_true]
      simp_rw [ite_mul, mul_ite, zero_mul, mul_zero, ite_self]
      have hinner (a : ι) : (∑ j : ι, (if i=a then
          if a=j then (↑(Fintype.card ι) : ℂ)⁻¹ * R i j * (↑(Fintype.card ι) : ℂ)⁻¹ else 0
          else 0)) = if i=a then (↑(Fintype.card ι) : ℂ)⁻¹ * R i a * (↑(Fintype.card ι) : ℂ)⁻¹ else 0 := by
        by_cases hi : i=a
        · subst a; simp
        · simp [hi]
      rw [show (∑ a : ι, ∑ j : ι, (if i=a then
          if a=j then (↑(Fintype.card ι) : ℂ)⁻¹ * R i j * (↑(Fintype.card ι) : ℂ)⁻¹ else 0
          else 0)) = ∑ a : ι, if i=a then
            (↑(Fintype.card ι) : ℂ)⁻¹ * R i a * (↑(Fintype.card ι) : ℂ)⁻¹ else 0 by simp_rw [hinner]]
      simp
      ring
    · intro b _ hb
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      simp [bellEffect,hb.symm]
    · simp
  rw [h,hR,mul_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]

#print axioms bellEffect_psd
#print axioms complement_bellEffect_psd
#print axioms bell_reference_success
end HeterogeneousPlatypus.OperationalConverse
