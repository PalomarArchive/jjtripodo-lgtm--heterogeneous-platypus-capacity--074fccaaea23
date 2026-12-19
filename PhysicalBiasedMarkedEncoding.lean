module

public import PhysicalBiasedOperationalRestriction
public import PlatypusMarkedDecoder
public import PlatypusMarkedBellFidelity

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel
open scoped ComplexOrder

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

def goodInputWord (x : ι → Bool) : ι → A := fun i => goodInput (x i)

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem goodInputWord_injective : Function.Injective (goodInputWord (ι := ι)) := by
  intro x y h
  funext i
  have hi := congrFun h i
  change goodInput (x i) = goodInput (y i) at hi
  cases hx : x i <;> cases hy : y i <;> simp_all [goodInput]

noncomputable def goodTensorWeight (p : ι → ℝ) (x z : ι → Bool) : ℝ :=
  ∏ i, goodWeight (p i) (x i) (z i)

omit [Fintype J] [DecidableEq J] in
theorem goodTensorWeight_normalizes (p : ι → ℝ) (x : ι → Bool) :
    ∑ z, goodTensorWeight p x z = 1 := by
  unfold goodTensorWeight
  rw [← Fintype.prod_sum]
  simp only [goodWeight_normalizes,Finset.prod_const_one]

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
theorem goodTensorWeight_nonneg (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (x z : ι → Bool) : 0 ≤ goodTensorWeight p x z :=
  Finset.prod_nonneg (fun i _ => goodWeight_nonneg (hp0 i) (hp1 i) _ _)

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
theorem goodTensorWeight_zero_offSupport (p : ι → ℝ) (x z : ι → Bool)
    (h : ¬ ∀ i, goodSupport (x i) (z i)) : goodTensorWeight p x z = 0 := by
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (goodWeight_zero_offSupport _ _ _ hi)

omit [Fintype J] [DecidableEq J] [DecidableEq ι] in
theorem goodTensorStinespring_sqrt (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (b : ι → B) (x z : ι → Bool) :
    tensorAmpHet p b (fun i => goodEnv (z i)) (goodInputWord x) =
      if b = (fun i => goodReceiver (x i) (z i)) then ((Real.sqrt (goodTensorWeight p x z) : ℝ) : ℂ) else 0 := by
  unfold goodInputWord
  rw [goodInput_tensor_entry]
  split
  · have h := Real.sqrt_prod (s := (Finset.univ : Finset ι))
      (x := fun i => goodWeight (p i) (x i) (z i)) (fun i _ => goodWeight_nonneg (hp0 i) (hp1 i) _ _)
    unfold goodTensorWeight
    rw [h]
    exact (map_prod Complex.ofRealHom _ _).symm
  · rfl

/-- Disjointly supported encoder into the favorable physical input span.
The per-word real coefficients determine the logical code. -/
noncomputable def markedBinEncoding (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    Matrix (ι → Bool) J ℂ :=
  fun x j => if h x=j then (g x : ℂ) else 0

noncomputable def markedBinPhysicalEncoding (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    Matrix (ι → A) J ℂ :=
  embeddingMatrixMarked ⟨goodInputWord,goodInputWord_injective⟩ * markedBinEncoding h g

/-- Per-branch amplitudes after wiring the physical encoder to the channel. -/
noncomputable def markedBinPhysicalColumns (p : ι → ℝ) (h : (ι → Bool) → J)
    (g : (ι → Bool) → ℝ) : Matrix (ι → B) (J × (ι → Bool)) ℂ :=
  fun b a => ∑ x, tensorAmpHet p b (fun i => goodEnv (a.2 i)) (goodInputWord x) *
      markedBinEncoding h g x a.1

/- Exact wiring to the concrete Stinespring matrix of the Platypus. -/
omit [Fintype J] in
theorem markedBinPhysical_wiring (p : ι → ℝ) (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (b : ι → B) (j : J) (z : ι → Bool) :
    (isoMatrixHet p * markedBinPhysicalEncoding h g) (b,fun i => goodEnv (z i)) j =
      markedBinPhysicalColumns p h g b (j,z) := by
  unfold markedBinPhysicalEncoding
  rw [← Matrix.mul_assoc,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  rw [Matrix.mul_apply,Finset.sum_eq_single (goodInputWord x)]
  · simp [isoMatrixHet,embeddingMatrixMarked]
  · intro y _ hy
    simp [embeddingMatrixMarked,hy]
  · simp

#print axioms goodTensorStinespring_sqrt
#print axioms markedBinPhysical_wiring
omit [Fintype J] in
theorem markedBinEncoding_isometry (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (hn : ∀ j, (∑ x, if h x=j then (g x)^2 else 0) = 1) :
    (markedBinEncoding h g)ᴴ * markedBinEncoding h g = 1 := by
  ext j k
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases hjk : j=k
  · subst k
    rw [ite_eq_left rfl]
    have he (x : ι → Bool) : (markedBinEncoding h g)ᴴ j x * markedBinEncoding h g x j =
        ((if h x=j then (g x)^2 else 0 : ℝ) : ℂ) := by
      by_cases hx : h x=j
      · simp [markedBinEncoding,Matrix.conjTranspose_apply,hx,pow_two]
      · simp [markedBinEncoding,Matrix.conjTranspose_apply,hx]
    simp_rw [he]
    have ht := (map_sum Complex.ofRealHom (fun x => if h x=j then (g x)^2 else 0) Finset.univ).symm
    exact ht.trans (by rw [hn j]; rfl)
  · rw [ite_eq_right hjk]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hh : h x=j
    · have hk : h x≠k := fun hk => hjk (hh.symm.trans hk)
      simp [markedBinEncoding,Matrix.conjTranspose_apply,hk]
    · simp [markedBinEncoding,Matrix.conjTranspose_apply,hh]

noncomputable def markedBinLikelihood (p : ι → ℝ) (h : (ι → Bool) → J)
    (g : (ι → Bool) → ℝ) (j : J) (z : ι → Bool) : ℝ :=
  ∑ x, if h x=j then goodTensorWeight p x z * (g x)^2 else 0

omit [Fintype J] in
theorem markedBinLikelihood_normalizes (p : ι → ℝ) (h : (ι → Bool) → J)
    (g : (ι → Bool) → ℝ)
    (hn : ∀ j, (∑ x, if h x=j then (g x)^2 else 0) = 1) (j : J) :
    (∑ z, markedBinLikelihood p h g j z) = 1 := by
  unfold markedBinLikelihood
  rw [Finset.sum_comm,← hn j]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : h x=j
  · simp only [hx,ite_true,← Finset.sum_mul,goodTensorWeight_normalizes,one_mul]
  · simp [hx]

#print axioms markedBinEncoding_isometry
#print axioms markedBinLikelihood_normalizes

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
theorem embeddingMarked_isometry {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (e : A ↪ B) : (embeddingMatrixMarked e)ᴴ * embeddingMatrixMarked e = 1 := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
  · have hi : (e i = e j) ↔ i=j := e.injective.eq_iff
    change star (embeddingMatrixMarked e (e i) i) * embeddingMatrixMarked e (e i) j = _
    simp [embeddingMatrixMarked,Matrix.one_apply,hi]
  · intro r _ hr
    change star (embeddingMatrixMarked e r i)*embeddingMatrixMarked e r j = 0
    simp [embeddingMatrixMarked,hr]
  · simp

omit [Fintype J] in
theorem markedBinPhysicalEncoding_isometry (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (hn : ∀ j, (∑ x, if h x=j then (g x)^2 else 0) = 1) :
    (markedBinPhysicalEncoding h g)ᴴ * markedBinPhysicalEncoding h g = 1 := by
  unfold markedBinPhysicalEncoding
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (embeddingMatrixMarked _),
      embeddingMarked_isometry,Matrix.mul_one,markedBinEncoding_isometry h g hn]

abbrev GoodAtom (ι : Type*) :=
  {a : (ι → Bool) × (ι → Bool) // ∀ i, goodSupport (a.1 i) (a.2 i)}

omit [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] in
def goodAtomEmbed : GoodAtom ι ↪ (ι → B) where
  toFun a := fun i => goodReceiver (a.1.1 i) (a.1.2 i)
  inj' := goodReceiver_product_injective

noncomputable def binAtomMatrix (p : ι → ℝ) (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    Matrix (GoodAtom ι) (J × (ι → Bool)) ℂ :=
  fun a c => if (h a.1.1,a.1.2)=c then ((Real.sqrt (goodTensorWeight p a.1.1 a.1.2) * g a.1.1 : ℝ) : ℂ) else 0

omit [DecidableEq ι] [Fintype J] in
theorem markAtom_disjoint (p : ι → ℝ) (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    ∀ b a c, a ≠ c → binAtomMatrix p h g b a = 0 ∨ binAtomMatrix p h g b c = 0 := by
  intro b a c hne
  by_cases hh : (h b.val.1, b.val.2) = a
  · right
    have hh' : (h b.val.1,b.val.2) ≠ c := fun he => hne (hh.symm.trans he)
    simp [binAtomMatrix,hh']
  · left
    simp [binAtomMatrix,hh]

omit [Fintype J] [DecidableEq J] in
theorem goodAtom_sum (f : (ι → Bool) × (ι → Bool) → ℂ) :
    (∑ a : GoodAtom ι, f a.val) =
      ∑ a, if ∀ i, goodSupport (a.1 i) (a.2 i) then f a else 0 := by
  have he := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset ((ι → Bool) × (ι → Bool))))
    (p := fun a => ∀ i, goodSupport (a.1 i) (a.2 i)) f
  rw [Finset.subtype_univ, Finset.sum_filter] at he
  exact he

omit [Fintype J] in
theorem markAtom_probability (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (a : J × (ι → Bool)) :
    (∑ b : GoodAtom ι, star (binAtomMatrix p h g b a) * binAtomMatrix p h g b a) =
      (markedBinLikelihood p h g a.1 a.2 : ℂ) := by
  classical
  let f (b : (ι → Bool) × (ι → Bool)) :=
    if (h b.1,b.2)=a then ((goodTensorWeight p b.1 b.2 * (g b.1)^2 : ℝ) : ℂ) else 0
  have hlocal (b : GoodAtom ι) : star (binAtomMatrix p h g b a) * binAtomMatrix p h g b a = f b := by
    by_cases hh : (h b.val.1,b.val.2)=a
    · have hw := Real.sq_sqrt (goodTensorWeight_nonneg p hp0 hp1 b.val.1 b.val.2)
      simp only [binAtomMatrix, f,hh,ite_true,Complex.star_def,Complex.conj_ofReal, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by rw [← pow_two,mul_pow,hw])
    · simp [binAtomMatrix,f,hh]
  simp_rw [hlocal]
  rw [goodAtom_sum]
  have he (b : (ι → Bool) × (ι → Bool)) :
      (if ∀ i, goodSupport (b.1 i) (b.2 i) then f b else 0) = f b := by
    by_cases hh : ∀ i, goodSupport (b.1 i) (b.2 i)
    · simp [hh]
    · simp [hh,f,goodTensorWeight_zero_offSupport p b.1 b.2 hh]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hf (x : ι → Bool) : (∑ z, f (x,z)) =
      (if h x=a.1 then ((goodTensorWeight p x a.2 * (g x)^2 : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_eq_single a.2]
    · simp [f,Prod.ext_iff]
    · intro z _ hz
      simp [f,Prod.ext_iff,hz]
    · simp
  simp_rw [hf]
  unfold markedBinLikelihood
  change _ = Complex.ofRealHom (∑ x, if h x=a.1 then goodTensorWeight p x a.2*(g x)^2 else 0)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp

#print axioms markAtom_probability
omit [Fintype J] in
theorem markedPhysical_eq_atoms (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    markedBinPhysicalColumns p h g = embeddingMatrixMarked goodAtomEmbed * binAtomMatrix p h g := by
  classical
  ext b a
  change (∑ x, tensorAmpHet p b (fun i => goodEnv (a.2 i)) (goodInputWord x) *
      markedBinEncoding h g x a.1) = _
  simp_rw [goodTensorStinespring_sqrt p hp0 hp1]
  rw [Matrix.mul_apply]
  let f (v : (ι → Bool) × (ι → Bool)) : ℂ :=
    (if b = (fun i => goodReceiver (v.1 i) (v.2 i)) then (1:ℂ) else 0) *
      (if (h v.1,v.2)=a then ((Real.sqrt (goodTensorWeight p v.1 v.2) * g v.1 : ℝ) : ℂ) else 0)
  change _ = ∑ v : GoodAtom ι, f v
  rw [goodAtom_sum]
  have he (v : (ι → Bool) × (ι → Bool)) :
      (if ∀ i, goodSupport (v.1 i) (v.2 i) then f v else 0) = f v := by
    by_cases hv : ∀ i, goodSupport (v.1 i) (v.2 i)
    · simp [hv]
    · simp [hv,f,goodTensorWeight_zero_offSupport p v.1 v.2 hv]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single a.2]
  · by_cases ha : h x=a.1
    · simp [f,markedBinEncoding,ha,Complex.ofReal_mul]
    · simp [f,markedBinEncoding,ha,Prod.ext_iff]
  · intro z _ hz
    simp [f,Prod.ext_iff,hz]
  · simp

omit [Fintype J] in
theorem markedPhysical_gram (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ) :
    (markedBinPhysicalColumns p h g)ᴴ * markedBinPhysicalColumns p h g =
      diagonal (fun a => (markedBinLikelihood p h g a.1 a.2 : ℂ)) := by
  classical
  rw [markedPhysical_eq_atoms p hp0 hp1 h g,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ _ (embeddingMatrixMarked _),embeddingMarked_isometry,Matrix.mul_one,
      disjoint_marked_gram (binAtomMatrix p h g) (markAtom_disjoint p h g)]
  exact congrArg diagonal (funext (markAtom_probability p hp0 hp1 h g))

#print axioms markedPhysical_eq_atoms
#print axioms markedPhysical_gram

noncomputable def physicalMarkedCodeBellOutput
    (p : ι → ℝ) (E₀ : Matrix (ι → A) J ℂ)
    (D : Matrix (J × ((ι → Bool) ⊕ (ι → B))) (ι → B) ℂ)
    (a b : J) (q : (ι → Bool) ⊕ (ι → B)) (z : ι → Bool) : ℂ :=
  (∑ y : ι → B, D (b,q) y * (isoMatrixHet p * E₀) (y,fun i => goodEnv (z i)) a) /
      (Real.sqrt (Fintype.card J : ℝ) : ℂ)

/-- Physical one-shot achievability from a normalized disjoint-bin input
whose classical marked environment distribution satisfies the given secrecy
bound. No decoder, norm or Bell overlap is assumed. -/
theorem physicalBins_bell_achievable (j0 : J)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (hn : ∀ j, (∑ x, if h x=j then (g x)^2 else 0) = 1)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hTV : (∑ a : J × (ι → Bool), |markedBinLikelihood p h g a.1 a.2/(Fintype.card J : ℝ) -
        markedOutputMass (markedBinLikelihood p h g) a.2/(Fintype.card J : ℝ)|) ≤ 2*δ) :
    ∃ (E₀ : Matrix (ι → A) J ℂ)
      (D : Matrix (J × ((ι → Bool) ⊕ (ι → B))) (ι → B) ℂ),
      E₀ᴴ*E₀=1 ∧ Dᴴ*D=1 ∧ (1-δ)^2 ≤ pureBellProjection (physicalMarkedCodeBellOutput p E₀ D) := by
  let V := markedBinPhysicalColumns p h g
  let u := markedBinLikelihood p h g
  have hu (j : J) (z : ι → Bool) : 0 ≤ u j z := by
    unfold u markedBinLikelihood
    apply Finset.sum_nonneg
    intro x _
    split
    · exact mul_nonneg (goodTensorWeight_nonneg p hp0 hp1 x z) (sq_nonneg _)
    · exact le_rfl
  have hV := markedPhysical_gram p hp0 hp1 h g
  change Vᴴ*V=diagonal (fun a => (u a.1 a.2 : ℂ)) at hV
  have h0 (a : J × (ι → Bool)) (ha : u a.1 a.2 = 0) (b : ι → B) : V b a = 0 := by
    have hh := congrFun (congrFun hV a) a
    change (∑ b, star (V b a)*V b a) = _ at hh
    rw [Matrix.diagonal_apply_eq,ha,Complex.ofReal_zero] at hh
    exact zero_marked_column V a hh b
  obtain ⟨_,D,hD,hbell⟩ := exists_marked_decoder_Bell_fidelity j0 V u hu
    (markedBinLikelihood_normalizes p h g hn) hV h0 hδ hTV
  refine ⟨markedBinPhysicalEncoding h g,D,markedBinPhysicalEncoding_isometry h g hn,hD,?_⟩
  have he : physicalMarkedCodeBellOutput p (markedBinPhysicalEncoding h g) D =
      markedDecoderBellOutput D V := by
    funext a b q z
    unfold physicalMarkedCodeBellOutput markedDecoderBellOutput
    rw [Matrix.mul_apply]
    simp_rw [markedBinPhysical_wiring]
    rfl
  rwa [he]

#print axioms physicalBins_bell_achievable

end HeterogeneousPlatypus