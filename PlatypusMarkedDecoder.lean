module

public import PhysicalBiasedChannel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset
open scoped ComplexOrder

variable {B C : Type*} [Fintype B] [Fintype C] [DecidableEq B]

noncomputable def markedRejectProjector (U : Matrix B C ℂ) : Matrix B B ℂ :=
  1 - U*Uᴴ

/-- Direct isometric completion of orthogonally marked receiver vectors.
The right summand is a reject space, never used on the encoded state. -/
noncomputable def markedDecoder (U : Matrix B C ℂ) : Matrix (C ⊕ B) B ℂ :=
  fun u b => Sum.elim (fun c => Uᴴ c b) (fun a => markedRejectProjector U a b) u

omit [Fintype B] in
theorem markedReject_hermitian (U : Matrix B C ℂ) :
    (markedRejectProjector U)ᴴ = markedRejectProjector U := by
  unfold markedRejectProjector
  simp

theorem markedReject_mul_marked (U : Matrix B C ℂ) (hU : U * (Uᴴ * U) = U) :
    markedRejectProjector U * U = 0 := by
  unfold markedRejectProjector
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hU,sub_self]

theorem markedReject_idempotent (U : Matrix B C ℂ) (hU : U * (Uᴴ * U) = U) :
    markedRejectProjector U * markedRejectProjector U = markedRejectProjector U := by
  unfold markedRejectProjector at *
  have hf : U*Uᴴ*(U*Uᴴ) = U*Uᴴ := by
    rw [← Matrix.mul_assoc (U*Uᴴ) U Uᴴ,Matrix.mul_assoc U Uᴴ U,hU]
  calc
    _ = 1 - U*Uᴴ - U*Uᴴ + (U*Uᴴ)*(U*Uᴴ) := by noncomm_ring
    _ = _ := by rw [hf,sub_add_cancel]

theorem markedDecoder_isometry (U : Matrix B C ℂ) (hU : U * (Uᴴ * U) = U) :
    (markedDecoder U)ᴴ * markedDecoder U = 1 := by
  have hh : (markedDecoder U)ᴴ * markedDecoder U =
      U*Uᴴ + (markedRejectProjector U)ᴴ * markedRejectProjector U := by
    ext a b
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply, Fintype.sum_sum_type,
      Matrix.add_apply, markedDecoder,Sum.elim_inl,Sum.elim_inr, star_star]
  rw [hh,markedReject_hermitian,markedReject_idempotent U hU]
  unfold markedRejectProjector
  abel

theorem markedDecoder_correct (U : Matrix B C ℂ) (hU : U * (Uᴴ * U) = U) :
    markedDecoder U * U = (fun u c => Sum.elim (fun a => (Uᴴ*U) a c) (fun _ => 0) u) := by
  ext u c
  cases u with
  | inl a => rfl
  | inr b =>
    change (markedRejectProjector U * U) b c = 0
    rw [markedReject_mul_marked U hU]
    rfl

#print axioms markedDecoder_isometry
#print axioms markedDecoder_correct
section
variable [DecidableEq C]

noncomputable def normalizeMarkedColumns (V : Matrix B C ℂ) (w : C → ℝ) : Matrix B C ℂ :=
  V * diagonal (fun i => ((Real.sqrt (w i))⁻¹ : ℂ))

/-- Complete a decoder for weighted orthogonal marked vectors, allowing
zero-norm branches. On the declared signal columns the reject rows are zero. -/
theorem exists_marked_decoder (V : Matrix B C ℂ) (w : C → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hgram : Vᴴ * V = diagonal (fun i => (w i : ℂ)))
    (hzero : ∀ i, w i = 0 → ∀ b, V b i = 0) :
    ∃ D : Matrix (C ⊕ B) B ℂ, Dᴴ * D = 1 ∧
      D*V = fun u c => Sum.elim (fun a =>
        (diagonal (fun i => (Real.sqrt (w i) : ℂ))) a c) (fun _ => 0) u := by
  let e (i : C) : ℂ := (Real.sqrt (w i) : ℂ)⁻¹
  let f (i : C) : ℂ := (Real.sqrt (w i) : ℂ)
  let d (i : C) : ℂ := if w i = 0 then 0 else 1
  let U := normalizeMarkedColumns V w
  have hV : U = V * diagonal e := rfl
  have hstar : (diagonal e)ᴴ = diagonal e := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [e]
    · simp [h,Ne.symm h]
  have hsquare (i : C) : f i * f i = (w i : ℂ) := by
    dsimp [f]
    exact_mod_cast Real.mul_self_sqrt (hw i)
  have heq (i : C) : e i * (w i : ℂ) * e i = d i := by
    by_cases hi : w i = 0
    · simp [d,e,hi]
    · have hf : f i ≠ 0 := by
        dsimp [f]
        exact_mod_cast (Real.sqrt_pos.mpr ((hw i).lt_of_ne (Ne.symm hi))).ne'
      rw [← hsquare i]
      change (f i)⁻¹ * (f i * f i) * (f i)⁻¹ = d i
      simp [d,hi,hf]
  have hn : Uᴴ * U = diagonal d := by
    rw [hV,Matrix.conjTranspose_mul,hstar, ← Matrix.mul_assoc,
      Matrix.mul_assoc (diagonal e) Vᴴ V,hgram,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact congrArg diagonal (funext heq)
  have hc : U * diagonal d = U := by
    ext b i
    rw [Matrix.mul_diagonal]
    by_cases hi : w i = 0
    · rw [hV,Matrix.mul_diagonal,hzero i hi b]
      simp
    · simp [d,hi]
  have hU : U * (Uᴴ * U) = U := by rw [hn,hc]
  have hv : V = U * diagonal f := by
    ext b i
    rw [Matrix.mul_diagonal,hV,Matrix.mul_diagonal]
    by_cases hi : w i = 0
    · simp [hzero i hi b]
    · have hf : f i ≠ 0 := by
        dsimp [f]
        exact_mod_cast (Real.sqrt_pos.mpr ((hw i).lt_of_ne (Ne.symm hi))).ne'
      change V b i = V b i * (f i)⁻¹ * f i
      rw [mul_assoc,inv_mul_cancel₀ hf,mul_one]
  have hdf : diagonal d * diagonal f = diagonal f := by
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : w i = 0 <;> simp [d,f,hi]
  refine ⟨markedDecoder U,markedDecoder_isometry U hU,?_⟩
  conv_lhs => rw [hv,← Matrix.mul_assoc,markedDecoder_correct U hU,hn]
  ext u c
  cases u with
  | inl i =>
    change (diagonal d * diagonal f) i c = _
    rw [hdf]
    rfl
  | inr b =>
    change (∑ x, (0:ℂ)*diagonal f x c) = 0
    simp
end

#print axioms exists_marked_decoder

section product
variable {J Z : Type*} [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z]

def markedOutputEmbed (j0 : J) : ((J × Z) ⊕ B) ↪ (J × (Z ⊕ B)) where
  toFun := Sum.elim (fun a => (a.1,Sum.inl a.2)) (fun b => (j0,Sum.inr b))
  inj' := by
    intro u v h
    cases u <;> cases v <;> simp_all [Sum.elim]
    exact Prod.ext h.1 h.2

def embeddingMatrixMarked {A R : Type*} [DecidableEq R] (e : A ↪ R) : Matrix R A ℂ :=
  fun r i => if r=e i then 1 else 0

omit [DecidableEq B] [Fintype B] [Fintype C] [Fintype J] [Fintype Z] [DecidableEq J] [DecidableEq Z] in
theorem embedding_matrix_entry {A R : Type*} [Fintype A] [DecidableEq R]
    (e : A ↪ R) {Q : Type*} (M : Matrix A Q ℂ) (a : A) (q : Q) :
    (embeddingMatrixMarked e * M) (e a) q = M a q := by
  rw [Matrix.mul_apply,Finset.sum_eq_single a]
  · simp [embeddingMatrixMarked]
  · intro i _ hi
    simp [embeddingMatrixMarked,show e a ≠ e i from fun h => hi (e.injective h).symm]
  · simp

theorem exists_product_marked_decoder (j0 : J)
    (V : Matrix B (J × Z) ℂ) (w : J × Z → ℝ)
    (hw : ∀ a, 0 ≤ w a)
    (hgram : Vᴴ * V = diagonal (fun a => (w a : ℂ)))
    (hzero : ∀ a, w a = 0 → ∀ b, V b a = 0) :
    ∃ D : Matrix (J × (Z ⊕ B)) B ℂ, Dᴴ * D = 1 ∧
      (∀ j z a, (D*V) (j,Sum.inl z) a =
        if (j,z)=a then (Real.sqrt (w a) : ℂ) else 0) ∧
      (∀ j r a, (D*V) (j,Sum.inr r) a = 0) := by
  obtain ⟨T,hT,hSig⟩ := exists_marked_decoder V w hw hgram hzero
  let e : ((J × Z) ⊕ B) ↪ (J × (Z ⊕ B)) := markedOutputEmbed j0
  let W := embeddingMatrixMarked e
  have hW : Wᴴ*W = 1 := by
    ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · have hi : (e i = e j) ↔ i=j := e.injective.eq_iff
      change star (W (e i) i) * W (e i) j = _
      simp [W,embeddingMatrixMarked,Matrix.one_apply,hi]
    · intro r _ hr
      change star (W r i)*W r j = 0
      simp [W,embeddingMatrixMarked,hr]
    · simp
  refine ⟨W*T,?_ ,?_ ,?_⟩
  · rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc Tᴴ Wᴴ W,
      hW,Matrix.mul_one,hT]
  · intro j z a
    rw [Matrix.mul_assoc]
    change (W*(T*V)) (e (Sum.inl (j,z))) a = _
    rw [embedding_matrix_entry e (T*V),hSig]
    simp only [Matrix.diagonal_apply,Sum.elim_inl]
    split <;> simp_all
  · intro j r a
    rw [Matrix.mul_assoc]
    by_cases hj : j=j0
    · subst j
      change (W*(T*V)) (e (Sum.inr r)) a = _
      rw [embedding_matrix_entry e (T*V),hSig]
      rfl
    · rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      rintro (⟨j',z⟩ | b) _
      · change (if (j,Sum.inr r) = (j',Sum.inl z) then (1:ℂ) else 0) * _ = 0
        simp
      · change (if (j,Sum.inr r) = (j0,Sum.inr b) then (1:ℂ) else 0) * _ = 0
        simp [hj]
end product

#print axioms exists_product_marked_decoder

section disjoint
variable [DecidableEq C]

/- Disjoint marked support makes the receiver Gram matrix diagonal. -/
omit [Fintype C] [DecidableEq B] in
theorem disjoint_marked_gram (V : Matrix B C ℂ)
    (hsupp : ∀ b a c, a ≠ c → V b a = 0 ∨ V b c = 0) :
    Vᴴ * V = diagonal (fun a => ∑ b, star (V b a) * V b a) := by
  ext a c
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases h : a=c
  · subst c
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    change star (V b a) * V b c = 0
    rcases hsupp b a c h with h | h <;> simp [h]

omit [Fintype C] [DecidableEq B] [DecidableEq C] in
theorem zero_marked_column (V : Matrix B C ℂ) (a : C)
    (h : (∑ b, star (V b a) * V b a) = 0) (b : B) : V b a = 0 := by
  have hr := congrArg Complex.re h
  simp only [Complex.re_sum,Complex.zero_re] at hr
  have hn (b : B) : 0 ≤ (star (V b a) * V b a).re := by
    simp only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (V b a).re, sq_nonneg (V b a).im]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hn b)).mp hr b (Finset.mem_univ b)
  have hv : (V b a).re ^ 2 + (V b a).im ^ 2 = 0 := by
    simpa only [RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      pow_two,neg_mul,sub_neg_eq_add] using hz
  apply Complex.ext <;> simp only [Complex.zero_re,Complex.zero_im] <;> nlinarith
end disjoint

#print axioms disjoint_marked_gram
#print axioms zero_marked_column

end HeterogeneousPlatypus