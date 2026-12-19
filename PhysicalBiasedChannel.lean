module

public import PhysicalHeterogeneousTensorFlow
public import PlatypusPhysicalReceiver

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusSectorAverage
open scoped ComplexOrder
set_option maxHeartbeats 2200000

noncomputable def ampHet (p : ℝ) (b : B) (e : E) (i : A) : ℂ :=
  if i = 0 then
    if b = 0 ∧ e = 0 then (Real.sqrt p : ℂ)
    else if b = 1 ∧ e = 1 then (Real.sqrt (1-p) : ℂ) else 0
  else if b = 2 ∧ ((i = 1 ∧ e = 0) ∨ (i = 2 ∧ e = 1)) then 1 else 0

noncomputable def receiverCoeffHet (p : ℝ) (b b' : B) (i j : A) : ℂ :=
  ∑ e : E, ampHet p b e i * ampHet p b' e j

noncomputable def environmentCoeffHet (p : ℝ) (e e' : E) (i j : A) : ℂ :=
  ∑ b : B, ampHet p b e i * ampHet p b e' j

theorem environmentCoeffHet_cross (p : ℝ) (e e' : E) (i j : A)
    (h : inputBlock i ≠ inputBlock j) : environmentCoeffHet p e e' i j = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases e <;> fin_cases e' <;>
    simp_all [inputBlock, environmentCoeffHet, ampHet]

theorem ampHet_eq_zero_of_blocks (p : ℝ) (b : B) (e : E) (i : A)
    (h : outputBlock b ≠ inputBlock i) : ampHet p b e i = 0 := by
  fin_cases i <;> fin_cases b <;> fin_cases e <;> simp_all [ampHet, inputBlock, outputBlock]

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def environmentHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ) (e e' : S → E) : ℂ :=
  ∑ i : S → A, ∑ j : S → A,
    (∏ k : S, environmentCoeffHet (p k) (e k) (e' k) (i k) (j k)) * ρ i j

noncomputable def receiverHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ) (b b' : S → B) : ℂ :=
  ∑ i : S → A, ∑ j : S → A,
    (∏ k : S, receiverCoeffHet (p k) (b k) (b' k) (i k) (j k)) * ρ i j

noncomputable def tensorAmpHet (p : S → ℝ) (b : S → B) (e : S → E) (i : S → A) : ℂ :=
  ∏ k : S, ampHet (p k) (b k) (e k) (i k)

noncomputable def dilatedHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ)
    (b b' : S → B) (e e' : S → E) : ℂ :=
  ∑ i : S → A, ∑ j : S → A, (tensorAmpHet p b e i * tensorAmpHet p b' e' j) * ρ i j

theorem environment_is_partial_traceHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ)
    (e e' : S → E) :
    (∑ b : S → B, dilatedHet p ρ b b e e') = environmentHet p ρ e e' := by
  unfold dilatedHet environmentHet environmentCoeffHet tensorAmpHet
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

theorem receiver_is_partial_traceHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ)
    (b b' : S → B) :
    (∑ e : S → E, dilatedHet p ρ b b' e e) = receiverHet p ρ b b' := by
  unfold dilatedHet receiverHet receiverCoeffHet tensorAmpHet
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

omit [DecidableEq S] in
private theorem get_disagreement {T : Type*} {f g : S → T} (h : f ≠ g) :
    ∃ k : S, f k ≠ g k := by
  classical
  by_contra! h'
  exact h (funext h')

theorem environment_inputPinchHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ) :
    environmentHet p (inputPinch ρ) = environmentHet p ρ := by
  funext e e'
  unfold environmentHet
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
  · simp [inputPinch, h]
  · obtain ⟨k, hk⟩ := get_disagreement h
    have hz : (∏ k : S, environmentCoeffHet (p k) (e k) (e' k) (i k) (j k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (environmentCoeffHet_cross (p k) _ _ _ _ hk)
    simp [hz]

private theorem receiverCoeffHet_zero_left (p : ℝ) (b b' : B) (i j : A)
    (h : outputBlock b ≠ inputBlock i) : receiverCoeffHet p b b' i j = 0 := by
  simp [receiverCoeffHet, ampHet_eq_zero_of_blocks p b _ i h]

private theorem receiverCoeffHet_zero_right (p : ℝ) (b b' : B) (i j : A)
    (h : outputBlock b' ≠ inputBlock j) : receiverCoeffHet p b b' i j = 0 := by
  simp [receiverCoeffHet, ampHet_eq_zero_of_blocks p b' _ j h]

theorem receiver_inputPinchHet (p : S → ℝ) (ρ : (S → A) → (S → A) → ℂ) :
    receiverHet p (inputPinch ρ) = outputPinch (receiverHet p ρ) := by
  funext b b'
  by_cases h : (fun k => outputBlock (b k)) = (fun k => outputBlock (b' k))
  · simp only [outputPinch, ite_eq_left h, receiverHet]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases g : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
    · simp [inputPinch, g]
    · obtain ⟨k, hk⟩ := get_disagreement g
      have hb := congrFun h k
      have hz : receiverCoeffHet (p k) (b k) (b' k) (i k) (j k) = 0 := by
        by_cases H : outputBlock (b k) = inputBlock (i k)
        · apply receiverCoeffHet_zero_right
          intro H'
          exact hk (H.symm.trans (hb.trans H'))
        · exact receiverCoeffHet_zero_left (p k) _ _ _ _ H
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul, zero_mul]
  · simp only [outputPinch, ite_eq_right h, receiverHet]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases g : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
    · obtain ⟨k, hk⟩ := get_disagreement h
      have hi := congrFun g k
      have hz : receiverCoeffHet (p k) (b k) (b' k) (i k) (j k) = 0 := by
        by_cases H : outputBlock (b k) = inputBlock (i k)
        · apply receiverCoeffHet_zero_right
          intro H'
          exact hk (H.trans (hi.trans H'.symm))
        · exact receiverCoeffHet_zero_left (p k) _ _ _ _ H
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul]
    · simp [inputPinch, g]


#print axioms environment_is_partial_traceHet
#print axioms receiver_is_partial_traceHet
#print axioms environment_inputPinchHet
#print axioms receiver_inputPinchHet

section
variable {ι : Type*}

theorem coeff_env_zeroHet (p : ι → ℝ) (i : ι) (hp0 : 0 ≤ p i) (hp1 : p i ≤ 1) (x y : Bool) :
    environmentCoeffHet (p i) (fromBit x) (fromBit y) 0 0 =
      if x = y then spinProb p i x else 0 := by
  have h0 : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have h1 : (Real.sqrt (1 - p i) : ℂ) * (Real.sqrt (1 - p i) : ℂ) = ((1-p i : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  cases x <;> cases y <;> norm_num [environmentCoeffHet, ampHet, fromBit, spinProb, Fin.sum_univ_succ, h0, h1]

theorem coeff_rec_zeroHet (p : ι → ℝ) (i : ι) (hp0 : 0 ≤ p i) (hp1 : p i ≤ 1) (x y : Bool) :
    receiverCoeffHet (p i) (if x then 1 else 0) (if y then 1 else 0) 0 0 =
      if x = y then spinProb p i x else 0 := by
  have h0 : (Real.sqrt (p i) : ℂ) * (Real.sqrt (p i) : ℂ) = (p i : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have h1 : (Real.sqrt (1 - p i) : ℂ) * (Real.sqrt (1 - p i) : ℂ) = ((1-p i : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  cases x <;> cases y <;> norm_num [receiverCoeffHet, ampHet, spinProb, Fin.sum_univ_succ, h0, h1]

theorem coeff_env_nonzeroHet (a : ℝ) (x y i j : Bool) :
    environmentCoeffHet a (fromBit x) (fromBit y) (if i then 2 else 1) (if j then 2 else 1) =
      if x=i ∧ y=j then 1 else 0 := by
  cases x <;> cases y <;> cases i <;> cases j <;>
    norm_num [environmentCoeffHet, ampHet, fromBit, Fin.sum_univ_succ]

theorem coeff_rec_nonzeroHet (a : ℝ) (i j : Bool) :
    receiverCoeffHet a 2 2 (if i then 2 else 1) (if j then 2 else 1) =
      if i=j then 1 else 0 := by
  cases i <;> cases j <;> norm_num [receiverCoeffHet, ampHet, Fin.sum_univ_succ]
end

#print axioms coeff_env_zeroHet
#print axioms coeff_rec_zeroHet

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spinMass_prodHet (p : ι → ℝ) (S : Finset ι) (b : Spin (Finset.univ \ S)) :
    (∏ k : ι, if hk : k ∈ S then (1:ℂ) else
      spinProb p k (b ⟨k,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hk⟩⟩)) = spinMass p b := by
  classical
  let f (k : ι) := if hk : k ∈ S then (1:ℂ) else
    spinProb p k (b ⟨k,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hk⟩⟩)
  change (∏ k, f k) = _
  rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ S)]
  have hS : (∏ k ∈ S,f k) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp [f,hk]
  rw [hS,mul_one]
  unfold spinMass
  rw [← Finset.prod_coe_sort]
  apply Finset.prod_congr rfl
  intro k _
  simp only [f,dite_eq_right (Finset.mem_sdiff.mp k.2).2]

theorem recv_same_prodHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (S : Finset ι) (b b' : Spin (Finset.univ \ S)) (x y : Spin S) :
    (∏ k : ι, receiverCoeffHet (p k) (outWord S b k) (outWord S b' k)
      (inWord S x k) (inWord S y k)) =
        if b=b' ∧ x=y then spinMass p b else 0 := by
  by_cases h : b=b' ∧ x=y
  · rcases h with ⟨rfl,rfl⟩
    rw [ite_eq_left ⟨rfl,rfl⟩,← spinMass_prodHet]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hi : k ∈ S
    · unfold inWord outWord
      simp only [dite_eq_left hi,coeff_rec_nonzeroHet,ite_true]
    · unfold inWord outWord
      simp only [dite_eq_right hi,coeff_rec_zeroHet p _ (hp0 _) (hp1 _),ite_true]
  · rw [ite_eq_right h]
    by_cases hbb : b=b'
    · have hn : x≠y := fun he => h ⟨hbb,he⟩
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      unfold inWord outWord
      simp only [dite_eq_left k.2,coeff_rec_nonzeroHet,ite_eq_right hk]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp hbb
      have hi := (Finset.mem_sdiff.mp k.2).2
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      unfold inWord outWord
      simp only [dite_eq_right hi,coeff_rec_zeroHet p _ (hp0 _) (hp1 _),ite_eq_right hk]

theorem recv_cross_prodHet (p : ι → ℝ) {S T : Finset ι} (h : S ≠ T)
    (b : Spin (Finset.univ \ S)) (b' : ι → B) (x y : Spin T) :
    (∏ k : ι, receiverCoeffHet (p k) (outWord S b k) (b' k) (inWord T x k) (inWord T y k)) = 0 := by
  classical
  have hk : ∃ k : ι, ¬ (k ∈ S ↔ k ∈ T) := by
    by_contra! hall
    exact h (Finset.ext hall)
  obtain ⟨k,hk⟩ := hk
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  unfold receiverCoeffHet
  apply Finset.sum_eq_zero
  intro e _
  have hm : outputBlock (outWord S b k) ≠ inputBlock (inWord T x k) := by
    unfold outWord inWord outputBlock inputBlock
    by_cases hs : k ∈ S <;> by_cases ht : k ∈ T
    · exact False.elim (hk (iff_true_intro hs |>.trans (iff_true_intro ht).symm))
    · simp [hs,ht]
    · simp only [dite_eq_right hs,dite_eq_left ht]
      split <;> split <;> decide
    · exact False.elim (hk (iff_false_intro hs |>.trans (iff_false_intro ht).symm))
  rw [ampHet_eq_zero_of_blocks _ _ _ _ hm,zero_mul]

def restriction {S : Finset ι} (x : Spin (Finset.univ : Finset ι)) : Spin S :=
  fun i => x ⟨i.1,Finset.mem_univ _⟩

theorem env_same_prodHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (S : Finset ι) (e e' : Spin (Finset.univ : Finset ι)) (x y : Spin S) :
    (∏ k : ι, environmentCoeffHet (p k) (environmentEquiv e k) (environmentEquiv e' k)
      (inWord S x k) (inWord S y k)) =
        if restriction (S := (Finset.univ : Finset ι) \ S) e =
          restriction (S := (Finset.univ : Finset ι) \ S) e' ∧
          restriction (S := S) e=x ∧ restriction (S := S) e'=y then spinMass p (restriction (S := Finset.univ \ S) e) else 0 := by
  let condition := restriction (S := (Finset.univ : Finset ι) \ S) e =
      restriction (S := (Finset.univ : Finset ι) \ S) e' ∧
      restriction (S := S) e=x ∧ restriction (S := S) e'=y
  change _ = if condition then _ else _
  by_cases h : condition
  · rw [ite_eq_left h,← spinMass_prodHet]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hi : k ∈ S
    · have h₁ := congrFun h.2.1 (⟨k,hi⟩ : {i // i ∈ S})
      have h₂ := congrFun h.2.2 (⟨k,hi⟩ : {i // i ∈ S})
      unfold restriction at h₁ h₂
      change environmentCoeffHet (p k) (fromBit (e ⟨k,_⟩)) (fromBit (e' ⟨k,_⟩)) _ _ = _
      unfold inWord
      simp only [dite_eq_left hi, coeff_env_nonzeroHet]
      simp [h₁,h₂]
    · have hd : k ∈ (Finset.univ : Finset ι) \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      have h₁ := congrFun h.1 (⟨k,hd⟩ : {i // i ∈ (Finset.univ : Finset ι) \ S})
      unfold restriction at h₁
      change environmentCoeffHet (p k) (fromBit (e ⟨k,_⟩)) (fromBit (e' ⟨k,_⟩)) _ _ = _
      unfold inWord
      simp only [dite_eq_right hi, coeff_env_zeroHet p _ (hp0 _) (hp1 _), ite_eq_left h₁]
      rfl
  · rw [ite_eq_right h]
    by_cases hh : restriction (S := (Finset.univ : Finset ι) \ S) e =
        restriction (S := (Finset.univ : Finset ι) \ S) e'
    · by_cases h₁ : restriction (S := S) e=x
      · have h₂ : restriction (S := S) e'≠y := fun he => h ⟨hh,h₁,he⟩
        obtain ⟨k,hk⟩ := Function.ne_iff.mp h₂
        apply Finset.prod_eq_zero (Finset.mem_univ k.1)
        change environmentCoeffHet (p k.1) (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
        unfold restriction at hk
        simp only [inWord, dite_eq_left k.2, coeff_env_nonzeroHet, hk, and_false,ite_false]
      · obtain ⟨k,hk⟩ := Function.ne_iff.mp h₁
        apply Finset.prod_eq_zero (Finset.mem_univ k.1)
        change environmentCoeffHet (p k.1) (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
        unfold restriction at hk
        simp only [inWord, dite_eq_left k.2, coeff_env_nonzeroHet, hk, false_and,ite_false]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp hh
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      change environmentCoeffHet (p k.1) (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
      unfold restriction at hk
      simp only [inWord, dite_eq_right (Finset.mem_sdiff.mp k.2).2, coeff_env_zeroHet p _ (hp0 _) (hp1 _), hk, ite_false]

end
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem orthogonal_columnsHet (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (i j : A) :
    ∑ b : B, ∑ e : E, ampHet a b e i * ampHet a b e j =
      if i = j then (1 : ℂ) else 0 := by
  have h0 : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha0
  have h1 : (Real.sqrt (1-a) : ℂ) * (Real.sqrt (1-a) : ℂ) = ((1-a : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr ha1)
  fin_cases i <;> fin_cases j <;> norm_num [ampHet, Fin.sum_univ_succ, h0, h1]

noncomputable def isoMatrixHet (p : ι → ℝ) : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ :=
  fun q x => tensorAmpHet p q.1 q.2 x

theorem amp_starHet (a : ℝ) (b : B) (e : E) (x : A) : star (ampHet a b e x) = ampHet a b e x := by
  unfold ampHet
  split
  · split
    · simp
    · split <;> simp
  · split <;> simp

omit [DecidableEq ι] in
theorem tensorAmp_starHet (p : ι → ℝ) (b : ι → B) (e : ι → E) (x : ι → A) :
    star (tensorAmpHet p b e x) = tensorAmpHet p b e x := by
  unfold tensorAmpHet
  change (starRingEnd ℂ) (∏ k, ampHet (p k) (b k) (e k) (x k)) = _
  rw [map_prod]
  simp only [starRingEnd_apply, amp_starHet]


theorem iso_gramHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : (isoMatrixHet p : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ)ᴴ * (isoMatrixHet p : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ) = 1 := by
  ext x y
  change (∑ q : (ι → B) × (ι → E), star (tensorAmpHet p q.1 q.2 x) * tensorAmpHet p q.1 q.2 y) =
    (if x=y then (1:ℂ) else 0)
  simp only [tensorAmp_starHet,Fintype.sum_prod_type]
  simp only [tensorAmpHet,← Finset.prod_mul_distrib]
  have he (b : ι → B) :
      (∑ e : ι → E, ∏ k, ampHet (p k) (b k) (e k) (x k) * ampHet (p k) (b k) (e k) (y k)) =
        ∏ k, ∑ e : E, ampHet (p k) (b k) e (x k) * ampHet (p k) (b k) e (y k) := by
    symm
    apply Fintype.prod_sum
  simp_rw [he]
  have he' :
      (∑ b : ι → B, ∏ k, ∑ e : E, ampHet (p k) (b k) e (x k) * ampHet (p k) (b k) e (y k)) =
        ∏ k, ∑ b : B, ∑ e : E, ampHet (p k) b e (x k) * ampHet (p k) b e (y k) := by
    symm
    apply Fintype.prod_sum
  rw [he']
  simp_rw [orthogonal_columnsHet _ (hp0 _) (hp1 _)]
  by_cases h : x=y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

noncomputable def fullOutputHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix ((ι → B) × (ι → E)) ((ι → B) × (ι → E)) ℂ :=
  isoMatrixHet p * ρ * (isoMatrixHet p)ᴴ

theorem fullOutput_entryHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) (b b' : ι → B) (e e' : ι → E) :
    fullOutputHet p ρ (b,e) (b',e') = dilatedHet p ρ b b' e e' := by
  unfold fullOutputHet dilatedHet
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,isoMatrixHet,tensorAmp_starHet,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fullOutput_psdHet (p : ι → ℝ) {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    (fullOutputHet p ρ).PosSemidef := hρ.mul_mul_conjTranspose_same (isoMatrixHet p)

theorem fullOutput_traceHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (fullOutputHet p ρ).trace = ρ.trace := by
  unfold fullOutputHet
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso_gramHet p hp0 hp1,one_mul]

theorem receiver_sumHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ) =
      ∑ e : ι → E, (fullOutputHet p ρ).submatrix (fun b => (b,e)) (fun b' => (b',e)) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, fullOutput_entryHet]
  exact (receiver_is_partial_traceHet p ρ b b').symm

theorem environment_sumHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ) =
      ∑ b : ι → B, (fullOutputHet p ρ).submatrix (fun e => (b,e)) (fun e' => (b,e')) := by
  ext e e'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, fullOutput_entryHet]
  exact (environment_is_partial_traceHet p ρ e e').symm

theorem receiver_psdHet (p : ι → ℝ) {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ) := by
  rw [receiver_sumHet p]
  exact Matrix.posSemidef_sum _ (fun e _ => (fullOutput_psdHet p hρ).submatrix (fun b => (b,e)))

theorem environment_psdHet (p : ι → ℝ) {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ) := by
  rw [environment_sumHet p]
  exact Matrix.posSemidef_sum _ (fun b _ => (fullOutput_psdHet p hρ).submatrix (fun e => (b,e)))

theorem receiver_traceHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.trace (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ) = ρ.trace := by
  rw [← fullOutput_traceHet p hp0 hp1 ρ, receiver_sumHet p, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem environment_traceHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.trace (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ) = ρ.trace := by
  rw [← fullOutput_traceHet p hp0 hp1 ρ, environment_sumHet p, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]

#print axioms iso_gramHet
#print axioms receiver_psdHet
#print axioms environment_traceHet
end

section
open PlatypusPhysicalDecompose PlatypusPhysicalReceiver PlatypusSectorEnsemble
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightedLiftHet (p : ι → ℝ) {S U : Finset ι} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) : Matrix (Spin U) (Spin U) ℂ :=
  let e := splitSpin hs
  (blockDiagonal (fun k : Spin (U \ S) => spinMass p k • ω)).submatrix e.symm e.symm

theorem weightedLift_entryHet (p : ι → ℝ) (S : Finset ι) (ω : Matrix (Spin S) (Spin S) ℂ)
    (e e' : Spin (Finset.univ : Finset ι)) :
      weightedLiftHet p (Finset.subset_univ S) ω e e' =
        if restriction (S := (Finset.univ : Finset ι) \ S) e =
            restriction (S := (Finset.univ : Finset ι) \ S) e'
        then spinMass p (restriction (S := Finset.univ \ S) e) *
          ω (restriction (S := S) e) (restriction (S := S) e') else 0 := by
  unfold weightedLiftHet
  simp only [submatrix_apply,blockDiagonal_apply,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem environment_decomposeHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.submatrix (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ) environmentEquiv environmentEquiv =
      ∑ S : Finset ι, weightedLiftHet p (Finset.subset_univ S) (compression ρ S) := by
  ext e e'
  change environmentHet p ρ (environmentEquiv e) (environmentEquiv e') = _
  rw [← environment_inputPinchHet p ρ]
  unfold environmentHet
  rw [collapse_inputs]
  simp only [Matrix.sum_apply,weightedLift_entryHet]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [env_same_prodHet p hp0 hp1]
  by_cases h : restriction (S := (Finset.univ : Finset ι) \ S) e =
      restriction (S := (Finset.univ : Finset ι) \ S) e'
  · simp only [h,true_and,ite_true,ite_mul,zero_mul]
    rw [Finset.sum_eq_single (restriction (S := S) e)]
    · simp [eq_comm]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · simp [h]

theorem weightedFiber_mulHet {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    (W : κ → Matrix α α ℂ) (M : Matrix (α × κ) (α × κ) ℂ) (k : κ) :
    blockFiber (blockDiagonal W * M) k = W k * blockFiber M k := by
  ext i j
  simp only [blockFiber, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp [blockDiagonal_apply]

omit [Fintype ι] in
theorem weightedLift_pairHet (p : ι → ℝ) {S U : Finset ι} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) (H : Matrix (Spin U) (Spin U) ℂ) :
    (weightedLiftHet p hs ω * H).trace = (ω * biasedSectorAverage p (S := S) H).trace := by
  let e := splitSpin hs
  let Z := H.submatrix e e
  let Y := blockDiagonal (fun k : Spin (U \ S) => spinMass p k • ω)
  have hh : H = Z.submatrix e.symm e.symm := by
    ext a b
    change H a b = H (e (e.symm a)) (e (e.symm b))
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have he : (∑ k, spinMass p k • blockFiber Z k) = biasedSectorAverage p (S := S) H := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, biasedSectorAverage, blockFiber]
    rfl
  calc
    (weightedLiftHet p hs ω * H).trace = (Y * Z).trace := by
      change (Y.submatrix e.symm e.symm * H).trace = _
      conv_lhs => rw [hh,submatrix_mul_equiv,PlatypusConcreteBudget.trace_reindex]
    _ = (ω * (∑ k, spinMass p k • blockFiber Z k)).trace := by
      rw [trace_fiber]
      simp only [Y,weightedFiber_mulHet,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
        Matrix.mul_sum,Matrix.trace_sum,smul_eq_mul]
    _ = _ := congrArg (fun M => (ω*M).trace) he

noncomputable def recvMassHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) (b : ι → B) : ℂ :=
  spinMass p (outBits b) * (compression ρ (outSector b)).trace

end

section
open PlatypusPhysicalDecompose PlatypusPhysicalReceiver
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def recvSectorMassHet (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ)
    (z : Σ S : Finset ι, Spin (Finset.univ \ S)) : ℂ :=
  spinMass p z.2 * (compression ρ z.1).trace

theorem receiver_same_sectorHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (ρ : Matrix (ι → A) (ι → A) ℂ) (S : Finset ι) (x y : Spin (Finset.univ \ S)) :
    receiverHet p (inputPinch ρ) (outWord S x) (outWord S y) =
       if x=y then recvSectorMassHet p ρ ⟨S,x⟩ else 0 := by
  unfold receiverHet
  rw [collapse_inputs,Finset.sum_eq_single S]
  · simp_rw [recv_same_prodHet p hp0 hp1]
    by_cases he : x=y
    · subst y
      simp only [true_and,ite_true,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ]
      simp [recvSectorMassHet, Matrix.trace, Matrix.diag, Finset.mul_sum]
    · simp [he]
  · intro T _ h
    simp [recv_cross_prodHet p (Ne.symm h)]
  · simp

theorem receiver_diagonalHet (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.submatrix (receiverHet p (inputPinch ρ) : Matrix (ι → B) (ι → B) ℂ)
       outputEquiv outputEquiv = diagonal (recvSectorMassHet p ρ) := by
  ext ⟨S,x⟩ ⟨T,y⟩
  change receiverHet p (inputPinch ρ) (outWord S x) (outWord T y) = _
  by_cases h : S=T
  · subst T
    rw [receiver_same_sectorHet p hp0 hp1]
    simp [diagonal_apply]
  · rw [receiver_inputPinchHet p ρ, outputPinch,
      ite_eq_right (fun h' => h ((outWord_eq_blocks S T x y).mp h'))]
    simp [h]
end

#print axioms environment_decomposeHet
#print axioms weightedLift_pairHet
#print axioms receiver_diagonalHet

end HeterogeneousPlatypus
