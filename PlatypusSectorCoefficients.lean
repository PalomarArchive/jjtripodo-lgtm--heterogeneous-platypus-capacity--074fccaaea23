module
public import PlatypusPhysicalSectors

@[expose] public section
namespace PlatypusSectorCoefficients
open Matrix Finset PlatypusPhysicalSectors PlatypusChannel PlatypusSectorAverage
open PlatypusMarkedSums
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bit_weight (S : Finset ι) :
    (Fintype.card (Spin (Finset.univ \ S)) : ℂ)⁻¹ = (1/2:ℂ)^miss S := by
  change (Fintype.card ({i // i ∈ (Finset.univ : Finset ι) \ S} → Bool) : ℂ)⁻¹ = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  simp [miss,one_div, inv_pow]

theorem prod_weight (S : Finset ι) :
    (∏ i : ι, if i ∈ S then (1:ℂ) else 1/2) = (1/2:ℂ)^miss S := by
  have h : (∏ i ∈ Finset.univ \ S, (1/2:ℂ)) *
      (∏ i ∈ S, (1:ℂ)) = (∏ i : ι, if i ∈ S then (1:ℂ) else 1/2) := by
    have ht := Finset.prod_sdiff (f := fun i : ι => if i ∈ S then (1:ℂ) else 1/2)
      (Finset.subset_univ S)
    rw [← ht]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_left hi]
  rw [← h, Finset.prod_const,Finset.prod_const, one_pow,mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ]
  rfl

theorem recv_same_prod (S : Finset ι) (b b' : Spin (Finset.univ \ S)) (x y : Spin S) :
    (∏ k : ι, receiverCoeff ca (outWord S b k) (outWord S b' k)
      (inWord S x k) (inWord S y k)) =
        if b=b' ∧ x=y then (1/2:ℂ)^miss S else 0 := by
  by_cases h : b=b' ∧ x=y
  · rcases h with ⟨rfl,rfl⟩
    rw [ite_eq_left ⟨rfl,rfl⟩,← prod_weight]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hi : k ∈ S
    · unfold inWord outWord
      simp only [dite_eq_left hi,ite_eq_left hi,coeff_rec_nonzero,ite_true]
    · unfold inWord outWord
      rw [dite_eq_right hi,dite_eq_right hi,ite_eq_right hi,coeff_rec_zero,ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hbb : b=b'
    · have hn : x≠y := fun he => h ⟨hbb,he⟩
      obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      unfold inWord outWord
      simp only [dite_eq_left k.2,coeff_rec_nonzero,ite_eq_right hk]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp hbb
      have hi := (Finset.mem_sdiff.mp k.2).2
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      unfold inWord outWord
      simp only [dite_eq_right hi,coeff_rec_zero,ite_eq_right hk]

theorem recv_cross_prod {S T : Finset ι} (h : S ≠ T)
    (b : Spin (Finset.univ \ S)) (b' : ι → B) (x y : Spin T) :
    (∏ k : ι, receiverCoeff ca (outWord S b k) (b' k) (inWord T x k) (inWord T y k)) = 0 := by
  classical
  have hk : ∃ k : ι, ¬ (k ∈ S ↔ k ∈ T) := by
    by_contra! hall
    exact h (Finset.ext hall)
  obtain ⟨k,hk⟩ := hk
  apply Finset.prod_eq_zero (Finset.mem_univ k)
  unfold receiverCoeff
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
  rw [amp_eq_zero_of_blocks _ _ _ _ hm,zero_mul]

def restriction {S : Finset ι} (x : Spin (Finset.univ : Finset ι)) : Spin S :=
  fun i => x ⟨i.1,Finset.mem_univ _⟩

theorem env_same_prod (S : Finset ι) (e e' : Spin (Finset.univ : Finset ι)) (x y : Spin S) :
    (∏ k : ι, environmentCoeff ca (environmentEquiv e k) (environmentEquiv e' k)
      (inWord S x k) (inWord S y k)) =
        if restriction (S := (Finset.univ : Finset ι) \ S) e =
          restriction (S := (Finset.univ : Finset ι) \ S) e' ∧
          restriction (S := S) e=x ∧ restriction (S := S) e'=y then (1/2:ℂ)^miss S else 0 := by
  let condition := restriction (S := (Finset.univ : Finset ι) \ S) e =
      restriction (S := (Finset.univ : Finset ι) \ S) e' ∧
      restriction (S := S) e=x ∧ restriction (S := S) e'=y
  change _ = if condition then _ else _
  by_cases h : condition
  · rw [ite_eq_left h,← prod_weight]
    apply Finset.prod_congr rfl
    intro k _
    by_cases hi : k ∈ S
    · have h₁ := congrFun h.2.1 (⟨k,hi⟩ : {i // i ∈ S})
      have h₂ := congrFun h.2.2 (⟨k,hi⟩ : {i // i ∈ S})
      unfold restriction at h₁ h₂
      change environmentCoeff ca (fromBit (e ⟨k,_⟩)) (fromBit (e' ⟨k,_⟩)) _ _ = _
      unfold inWord
      simp only [dite_eq_left hi, coeff_env_nonzero, ite_eq_left hi]
      simp [h₁,h₂]
    · have hd : k ∈ (Finset.univ : Finset ι) \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
      have h₁ := congrFun h.1 (⟨k,hd⟩ : {i // i ∈ (Finset.univ : Finset ι) \ S})
      unfold restriction at h₁
      change environmentCoeff ca (fromBit (e ⟨k,_⟩)) (fromBit (e' ⟨k,_⟩)) _ _ = _
      unfold inWord
      simp only [dite_eq_right hi, coeff_env_zero, ite_eq_left h₁, ite_eq_right hi]
  · rw [ite_eq_right h]
    by_cases hh : restriction (S := (Finset.univ : Finset ι) \ S) e =
        restriction (S := (Finset.univ : Finset ι) \ S) e'
    · by_cases h₁ : restriction (S := S) e=x
      · have h₂ : restriction (S := S) e'≠y := fun he => h ⟨hh,h₁,he⟩
        obtain ⟨k,hk⟩ := Function.ne_iff.mp h₂
        apply Finset.prod_eq_zero (Finset.mem_univ k.1)
        change environmentCoeff ca (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
        unfold restriction at hk
        simp only [inWord, dite_eq_left k.2, coeff_env_nonzero, hk, and_false,ite_false]
      · obtain ⟨k,hk⟩ := Function.ne_iff.mp h₁
        apply Finset.prod_eq_zero (Finset.mem_univ k.1)
        change environmentCoeff ca (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
        unfold restriction at hk
        simp only [inWord, dite_eq_left k.2, coeff_env_nonzero, hk, false_and,ite_false]
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp hh
      apply Finset.prod_eq_zero (Finset.mem_univ k.1)
      change environmentCoeff ca (fromBit (e ⟨k.1,_⟩)) (fromBit (e' ⟨k.1,_⟩)) _ _ = _
      unfold restriction at hk
      simp only [inWord, dite_eq_right (Finset.mem_sdiff.mp k.2).2, coeff_env_zero, hk, ite_false]

#print axioms recv_same_prod
#print axioms env_same_prod
end PlatypusSectorCoefficients
