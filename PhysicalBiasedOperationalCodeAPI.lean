module

public import PhysicalBiasedFlip
public import PhysicalBiasedMarkedEncoding
public import PlatypusOperationalEncoderConverse

@[expose] public section
namespace HeterogeneousPlatypus
open Matrix BigOperators OperationalConverse PlatypusChannel
variable {J Z : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [Fintype Z]

omit [Nonempty J] [Fintype Z] in
private theorem bellEffect_mul_apply (Y : Matrix (J × J) Z ℂ) (i j : J) (z : Z) :
    ((bellEffect (ι := J) : Matrix (J×J) (J×J) ℂ) * Y) (i,j) z =
      if i=j then (Fintype.card J : ℂ)⁻¹ * (∑ k, Y (k,k) z) else 0 := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : i=j
  · simp [bellEffect,h,Finset.mul_sum]
  · simp [bellEffect,h]

private theorem bell_trace_gram (Y : Matrix (J × J) Z ℂ) :
    ((Y*Yᴴ)*bellEffect).trace.re =
      (∑ z, Complex.normSq (∑ j, Y (j,j) z))/(Fintype.card J : ℝ) := by
  classical
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have hz (z : Z) :
      ((Yᴴ * (bellEffect (ι := J) * Y)) : Matrix Z Z ℂ) z z =
        (Fintype.card J : ℂ)⁻¹ * (∑ j, Y (j,j) z) * star (∑ j, Y (j,j) z) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply,bellEffect_mul_apply,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← Finset.sum_mul, ← star_sum]
    ring
  simp only [Matrix.trace,Matrix.diag,hz,Complex.re_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz'
  rw [mul_assoc, Complex.star_def, Complex.mul_conj]
  have hm : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J).ne'
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,Complex.ofReal_re]
  ring

section Shared
variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]
noncomputable def markedDecoderSlice (D : Matrix (J × Q) (ι → B) ℂ) (q : Q) :
    Matrix J (ι → B) ℂ := fun j y => D (j,q) y

omit [DecidableEq J] [Nonempty J] [DecidableEq ι] in
theorem markedDecoderSlice_complete (D : Matrix (J × Q) (ι → B) ℂ) (hD : Dᴴ*D=1) :
    (∑ q, (markedDecoderSlice D q)ᴴ*markedDecoderSlice D q) = 1 := by
  ext i j
  have h := congrArg (fun C : Matrix (ι → B) (ι → B) ℂ => C i j) hD
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,markedDecoderSlice]
  rw [Finset.sum_comm]
  simpa only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply] using h

omit [Nonempty J] [Fintype Q] in
private theorem markedDecoder_lifted_apply (p : ι → ℝ) (E : Matrix (ι→A) J ℂ)
    (D : Matrix (J×Q) (ι→B) ℂ) (q : Q) (r j : J) (z : ι→Fin 2) :
    ((liftedDecoder (ι:=J) (markedDecoderSlice D) q * regroupedPureWord p E :
       Matrix (J×J) (ι→Fin 2) ℂ)) (r,j) z =
      ∑ y, D (j,q) y * (isoMatrixHet p * E) (y,z) r := by
  classical
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [liftedDecoder,Matrix.kroneckerMap_apply,Matrix.one_apply,regroupedPureWord,physicalPureWord,markedDecoderSlice]
theorem markedCodeFidelity_fullEnv (p : ι → ℝ) (E : Matrix (ι→A) J ℂ)
    (D : Matrix (J×Q) (ι→B) ℂ) :
    physicalBellCodeFidelity p (fun _ : Unit => E) (markedDecoderSlice D) =
      (∑ q, ∑ z : ι→Fin 2, Complex.normSq
        (∑ j, ∑ y, D (j,q) y * (isoMatrixHet p * E) (y,z) j)) /
        (Fintype.card J : ℝ)^2 := by
  classical
  let R := regroupedPureWord p E
  let K := liftedDecoder (ι:=J) (markedDecoderSlice D)
  let c : ℂ := (Fintype.card J : ℂ)⁻¹
  have hgram (q : Q) : K q * (R * Rᴴ) * (K q)ᴴ = (K q * R) * (K q * R)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (krausApply K (c • ∑ _ : Unit, R * Rᴴ) * bellEffect).trace.re = _
  simp only [Fintype.sum_unique, krausApply,Matrix.mul_smul,Matrix.smul_mul,hgram,
    Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  change (c * ((K q * R) * (K q * R)ᴴ * bellEffect).trace).re = _
  unfold c
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,bell_trace_gram]
  simp only [K,R,markedDecoder_lifted_apply]
  ring

private def goodEnvEquiv : Bool ≃ Fin 2 where
  toFun := goodEnv
  invFun := fun i => i = 1
  left_inv := by intro i; cases i <;> decide
  right_inv := by intro i; fin_cases i <;> decide

theorem physicalMarkedProjection_is_code_fidelity (p : ι → ℝ) (E : Matrix (ι→A) J ℂ)
    (D : Matrix (J × ((ι→Bool) ⊕ (ι→B))) (ι→B) ℂ) :
    pureBellProjection (physicalMarkedCodeBellOutput p E D) =
      physicalBellCodeFidelity p (fun _ : Unit => E) (markedDecoderSlice D) := by
  classical
  rw [markedCodeFidelity_fullEnv]
  let e : (ι→Bool) ≃ (ι→Fin 2) := Equiv.piCongrRight (fun _ => goodEnvEquiv)
  have hsum (f : (ι→Fin 2) → ℝ) : (∑ z, f z) = ∑ z : ι→Bool, f (fun i => goodEnv (z i)) := by
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  have hm : 0 < (Fintype.card J : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  simp only [pureBellProjection,physicalMarkedCodeBellOutput]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  rw [hsum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z hz
  rw [← Finset.sum_div,Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hm.le]
  rw [Complex.normSq_div,Complex.normSq_ofReal,Real.mul_self_sqrt hm.le]
  ring

#print axioms physicalMarkedProjection_is_code_fidelity

theorem physicalBins_completeKraus (j0 : J)
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (h : (ι → Bool) → J) (g : (ι → Bool) → ℝ)
    (hn : ∀ j, (∑ x, if h x=j then (g x)^2 else 0) = 1)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hTV : (∑ a : J × (ι → Bool),
      |markedBinLikelihood p h g a.1 a.2/(Fintype.card J : ℝ) -
        markedOutputMass (markedBinLikelihood p h g) a.2/(Fintype.card J : ℝ)|) ≤ 2*δ) :
    ∃ (L : Unit → Matrix (ι→A) J ℂ)
      (D : ((ι→Bool) ⊕ (ι→B)) → Matrix J (ι→B) ℂ),
      (∑ a, (L a)ᴴ * L a)=1 ∧ (∑ a, (D a)ᴴ * D a)=1 ∧
      (1-δ)^2 ≤ physicalBellCodeFidelity p L D := by
  obtain ⟨E,D,hE,hD,hF⟩ := physicalBins_bell_achievable j0 p hp0 hp1 h g hn hδ hTV
  exact ⟨fun _ => E, markedDecoderSlice D, by simpa using hE, markedDecoderSlice_complete D hD,
    (physicalMarkedProjection_is_code_fidelity p E D) ▸ hF⟩

#print axioms physicalBins_completeKraus

end Shared
section Flip
variable {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q]

theorem singleEncoderFidelity_fullEnv (p : ι → ℝ) (L : Matrix (ι→A) J ℂ)
    (D : Q → Matrix J (ι→B) ℂ) :
    physicalBellCodeFidelity p (fun _ : Unit => L) D =
      (∑ q, ∑ z : ι→Fin 2, Complex.normSq
        (∑ j, ∑ y, D q j y * (isoMatrixHet p * L) (y,z) j)) /
        (Fintype.card J : ℝ)^2 := by
  classical
  let R := regroupedPureWord p L
  let K := liftedDecoder (ι:=J) D
  let c : ℂ := (Fintype.card J : ℂ)⁻¹
  have hgram (q : Q) : K q * (R * Rᴴ) * (K q)ᴴ = (K q * R) * (K q * R)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  change (krausApply K (c • ∑ _ : Unit, R * Rᴴ) * bellEffect).trace.re = _
  simp only [Fintype.sum_unique,krausApply,Matrix.mul_smul,Matrix.smul_mul,hgram,
    Matrix.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro q hq
  change (c * ((K q * R) * (K q * R)ᴴ * bellEffect).trace).re = _
  unfold c
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,bell_trace_gram]
  have hK (r j : J) (z : ι→Fin 2) :
      ((K q * R : Matrix (J×J) (ι→Fin 2) ℂ)) (r,j) z =
      ∑ y, D q j y * (isoMatrixHet p * L) (y,z) r := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp [K,R,liftedDecoder,Matrix.kroneckerMap_apply,Matrix.one_apply,regroupedPureWord,physicalPureWord]
  simp only [hK]
  ring

omit [DecidableEq ι] in
theorem physicalIso_flip_word (p : ι → ℝ) (mask : ι→Bool)
    (b : ι→B) (e : ι→Fin 2) (x : ι→A) :
    isoMatrixHet (paramFlipHet p mask)
      (wordFlipHet receiverFlipHet mask b, wordFlipHet environmentFlipHet mask e)
      (wordFlipHet inputFlipHet mask x) =
    isoMatrixHet p (b,e) x := by
  unfold isoMatrixHet
  apply Finset.prod_congr rfl
  intro i _
  cases hi : mask i <;> simp [wordFlipHet,chooseFlipHet,paramFlipHet,hi,amp_flipHet]

theorem singleEncoderFidelity_flip (p : ι→ℝ) (mask : ι→Bool)
    (L : Matrix (ι→A) J ℂ) (D : Q→Matrix J (ι→B) ℂ) :
    physicalBellCodeFidelity (paramFlipHet p mask)
      (fun _ : Unit => L.submatrix (wordFlipHet inputFlipHet mask).symm id)
      (fun q => (D q).submatrix id (wordFlipHet receiverFlipHet mask).symm) =
      physicalBellCodeFidelity p (fun _ : Unit => L) D := by
  classical
  rw [singleEncoderFidelity_fullEnv,singleEncoderFidelity_fullEnv]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  conv_lhs => rw [← (wordFlipHet environmentFlipHet mask).bijective.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  conv_lhs => rw [← (wordFlipHet receiverFlipHet mask).bijective.sum_comp]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [Matrix.submatrix_apply,id_eq,Equiv.symm_apply_apply]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => rw [← (wordFlipHet inputFlipHet mask).bijective.sum_comp]
  apply Finset.sum_congr rfl
  intro x hx
  simp [physicalIso_flip_word,Matrix.submatrix_apply]

#print axioms singleEncoderFidelity_flip
theorem transported_complete_code (p : ι→ℝ) (mask : ι→Bool) (L : Matrix (ι→A) J ℂ)
    (D : Q→Matrix J (ι→B) ℂ) (hL : Lᴴ*L=1) (hD : (∑ q,(D q)ᴴ * D q)=1) :
    ∃ (L' : Unit → Matrix (ι→A) J ℂ) (D' : Q → Matrix J (ι→B) ℂ),
      (∑ a,(L' a)ᴴ*L' a)=1 ∧ (∑ q,(D' q)ᴴ*D' q)=1 ∧
      physicalBellCodeFidelity (paramFlipHet p mask) L' D' =
        physicalBellCodeFidelity p (fun _ : Unit => L) D := by
  classical
  let P := (wordFlipHet inputFlipHet mask)
  let W := (wordFlipHet receiverFlipHet mask)
  refine ⟨fun _ => L.submatrix P.symm id,fun q => (D q).submatrix id W.symm,?_,?_,singleEncoderFidelity_flip p mask L D⟩
  · ext i j
    rw [Fintype.sum_unique]
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    conv_lhs => rw [← P.bijective.sum_comp]
    simp only [Equiv.symm_apply_apply]
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply] using
      congrArg (fun C : Matrix J J ℂ => C i j) hL
  · ext i j
    have h := congrArg (fun C : Matrix (ι→B) (ι→B) ℂ => C (W.symm i) (W.symm j)) hD
    simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,
      id_eq,Matrix.one_apply,Equiv.apply_eq_iff_eq] using h

#print axioms transported_complete_code

end Flip


end HeterogeneousPlatypus

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel OperationalConverse
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem goodTensorWeight_one (x z : ι → Bool) :
    goodTensorWeight (fun _ : ι => 1) x z = if z = (fun _ => false) then 1 else 0 := by
  unfold goodTensorWeight
  by_cases h : z=(fun _ => false)
  · subst z
    simp [goodWeight]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      have e : z i = true := by cases hz : z i <;> simp_all
      simp [goodWeight,e])

theorem noiselessPlatypusOne_BellCode :
    ∃ (E₀ : Matrix (ι → A) (ι → Bool) ℂ)
      (D : Matrix ((ι → Bool) × ((ι → Bool) ⊕ (ι → B))) (ι → B) ℂ),
      E₀ᴴ*E₀=1 ∧ Dᴴ*D=1 ∧
        1 ≤ pureBellProjection (physicalMarkedCodeBellOutput (fun _ : ι => 1) E₀ D) := by
  let p : ι → ℝ := fun _ => 1
  let g : (ι → Bool) → ℝ := fun _ => 1
  have hn (j : ι → Bool) : (∑ x, if id x=j then (g x)^2 else 0) = 1 := by simp [g]
  have hlik (j z : ι → Bool) :
      markedBinLikelihood p id g j z = if z = (fun _ => false) then 1 else 0 := by
    unfold markedBinLikelihood
    simp_rw [p,goodTensorWeight_one]
    simp [g]
  have hm : (Fintype.card (ι → Bool) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ι → Bool)).ne'
  have he (z : ι → Bool) :
      markedOutputMass (markedBinLikelihood p id g) z = (if z=(fun _ => false) then 1 else 0) := by
    unfold markedOutputMass
    simp only [hlik, Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    field_simp
  have htv : (∑ a : (ι → Bool) × (ι → Bool),
    |markedBinLikelihood p id g a.1 a.2/(Fintype.card (ι → Bool) : ℝ) -
      markedOutputMass (markedBinLikelihood p id g) a.2/(Fintype.card (ι → Bool) : ℝ)|) ≤ 2*(0:ℝ) := by
    simp only [hlik,he,sub_self,abs_zero,Finset.sum_const_zero,mul_zero,le_refl]
  obtain ⟨E₀,D,hE,hD,hF⟩ := physicalBins_bell_achievable (fun _ : ι => false)
    p (fun _ => zero_le_one) (fun _ => le_rfl) id g hn (show (0:ℝ)≤1 by norm_num) htv
  exact ⟨E₀,D,hE,hD,by simpa using hF⟩

#print axioms noiselessPlatypusOne_BellCode
theorem noiselessPlatypusOne_completeKraus :
    ∃ (L : Unit → Matrix (ι→A) (ι→Bool) ℂ)
      (D : ((ι→Bool) ⊕ (ι→B)) → Matrix (ι→Bool) (ι→B) ℂ),
      (∑ a, (L a)ᴴ * L a)=1 ∧ (∑ a, (D a)ᴴ * D a)=1 ∧
      1 ≤ physicalBellCodeFidelity (fun _ : ι => 1) L D := by
  obtain ⟨E,D,hE,hD,hF⟩ := noiselessPlatypusOne_BellCode (ι := ι)
  exact ⟨fun _ => E, markedDecoderSlice D, by simpa using hE, markedDecoderSlice_complete D hD,
    (physicalMarkedProjection_is_code_fidelity _ E D) ▸ hF⟩

#print axioms noiselessPlatypusOne_completeKraus
end HeterogeneousPlatypus
