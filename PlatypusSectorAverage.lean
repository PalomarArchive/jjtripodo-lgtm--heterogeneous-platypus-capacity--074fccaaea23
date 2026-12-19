module
public import PlatypusPartitionMonotone

@[expose] public section
namespace PlatypusSectorAverage
open Finset Matrix
variable {ι : Type*} [DecidableEq ι]

def Spin (S : Finset ι) := {i // i ∈ S} → Bool
instance (S : Finset ι) : Fintype (Spin S) :=
  inferInstanceAs (Fintype ({i // i ∈ S} → Bool))
instance (S : Finset ι) : DecidableEq (Spin S) :=
  inferInstanceAs (DecidableEq ({i // i ∈ S} → Bool))
instance (S : Finset ι) : Nonempty (Spin S) := ⟨fun _ => false⟩

def amalgam {S T : Finset ι} (a : Spin S) (b : Spin (T \ S)) : Spin T :=
  fun i => if hi : i.1 ∈ S then a ⟨i.1,hi⟩
    else b ⟨i.1,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩

theorem amalgam_left {S T : Finset ι} (a : Spin S) (b : Spin (T \ S))
    {i : ι} (hiS : i ∈ S) (hiT : i ∈ T) :
    amalgam a b ⟨i,hiT⟩ = a ⟨i,hiS⟩ := by simp [amalgam,hiS]

theorem amalgam_right {S T : Finset ι} (a : Spin S) (b : Spin (T \ S))
    {i : ι} (hi : i ∈ T \ S) :
    amalgam a b ⟨i,(Finset.mem_sdiff.mp hi).1⟩ = b ⟨i,hi⟩ := by
  simp [amalgam,(Finset.mem_sdiff.mp hi).2]

def splitSpin {S T : Finset ι} (hST : S ⊆ T) : Spin S × Spin (T \ S) ≃ Spin T where
  toFun p := amalgam p.1 p.2
  invFun x :=
    (fun i => x ⟨i.1,hST i.2⟩,fun i => x ⟨i.1,(Finset.mem_sdiff.mp i.2).1⟩)
  left_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> funext i
    · exact amalgam_left a b i.2 _
    · exact amalgam_right a b i.2
  right_inv := by
    intro x
    funext i
    by_cases hi : i.1 ∈ S
    · simp [amalgam,hi]
    · simp [amalgam,hi]

theorem diff_chain {S T U : Finset ι} (hST : S ⊆ T) (_hTU : T ⊆ U) :
    U \ T = (U \ S) \ (T \ S) := by
  ext i
  simp only [Finset.mem_sdiff]
  constructor
  · rintro ⟨hu,ht⟩
    exact ⟨⟨hu,fun hs => ht (hST hs)⟩,fun h => ht h.1⟩
  · rintro ⟨⟨hu,hs⟩,ht⟩
    exact ⟨hu,fun h => ht ⟨h,hs⟩⟩

def reSpin {S T : Finset ι} (h : S = T) : Spin S ≃ Spin T := h ▸ Equiv.refl _

omit [DecidableEq ι] in
theorem reSpin_apply {S T : Finset ι} (h : S = T) (x : Spin S) (i : ι)
    (hiS : i ∈ S) (hiT : i ∈ T) : reSpin h x ⟨i,hiT⟩ = x ⟨i,hiS⟩ := by
  subst T
  rfl

def joinOutside {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U) :
    Spin (T \ S) × Spin (U \ T) ≃ Spin (U \ S) :=
  (Equiv.prodCongr (Equiv.refl _) (reSpin (diff_chain hST hTU))).trans
    (splitSpin (fun _ hi => Finset.mem_sdiff.mpr ⟨hTU (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩))

theorem joinOutside_coherent {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U)
    (a : Spin S) (b : Spin (T \ S)) (c : Spin (U \ T)) :
    amalgam (amalgam a b) c = amalgam a (joinOutside hST hTU (b,c)) := by
  funext i
  by_cases hs : i.1 ∈ S
  · rw [amalgam_left _ _ (hST hs), amalgam_left _ _ hs, amalgam_left _ _ hs]
  · by_cases ht : i.1 ∈ T
    · have hi : i.1 ∈ T \ S := Finset.mem_sdiff.mpr ⟨ht,hs⟩
      have hi' : i.1 ∈ U \ S := Finset.mem_sdiff.mpr ⟨i.2,hs⟩
      rw [amalgam_left _ _ ht, amalgam_right _ _ hi, amalgam_right _ _ hi']
      change b ⟨i.1,hi⟩ =
        amalgam b (reSpin (diff_chain hST hTU) c) ⟨i.1,hi'⟩
      rw [amalgam_left _ _ hi]
    · have hi : i.1 ∈ U \ T := Finset.mem_sdiff.mpr ⟨i.2,ht⟩
      have hi' : i.1 ∈ U \ S := Finset.mem_sdiff.mpr ⟨i.2,hs⟩
      have hi'' : i.1 ∈ (U \ S) \ (T \ S) :=
        Finset.mem_sdiff.mpr ⟨hi',fun h => ht (Finset.mem_sdiff.mp h).1⟩
      rw [amalgam_right _ _ hi, amalgam_right _ _ hi']
      change c ⟨i.1,hi⟩ =
        amalgam b (reSpin (diff_chain hST hTU) c) ⟨i.1,hi'⟩
      rw [amalgam_right _ _ hi'', reSpin_apply _ _ _ hi]

noncomputable def sectorAverage {S U : Finset ι} (H : Matrix (Spin U) (Spin U) ℂ) :
    Matrix (Spin S) (Spin S) ℂ :=
  fun a b => (∑ c : Spin (U \ S), H (amalgam a c) (amalgam b c)) /
    (Fintype.card (Spin (U \ S)) : ℂ)

theorem sectorAverage_herm {S U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) : (sectorAverage (S := S) H).IsHermitian := by
  ext a b
  change (starRingEnd ℂ) ((∑ c : Spin (U \ S), H (amalgam b c) (amalgam a c)) /
    (Fintype.card (Spin (U \ S)) : ℂ)) = _
  rw [map_div₀, map_natCast, map_sum]
  unfold sectorAverage
  apply congrArg (fun z => z / (Fintype.card (Spin (U \ S)) : ℂ))
  apply Finset.sum_congr rfl
  intro c _
  exact congrFun (congrFun hH.eq (amalgam a c)) (amalgam b c)

theorem sectorAverage_tower {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U)
    (H : Matrix (Spin U) (Spin U) ℂ) :
    sectorAverage (S := S) (sectorAverage (S := T) H) = sectorAverage H := by
  ext a b
  unfold sectorAverage
  rw [← Finset.sum_div, div_div]
  have hc := Fintype.card_congr (joinOutside hST hTU)
  rw [Fintype.card_prod] at hc
  rw [← Nat.cast_mul, Nat.mul_comm (Fintype.card (Spin (U \ T))), hc]
  apply congrArg (fun z => z / (Fintype.card (Spin (U \ S)) : ℂ))
  let f (p : Spin (T \ S) × Spin (U \ T)) :=
    H (amalgam (amalgam a p.1) p.2) (amalgam (amalgam b p.1) p.2)
  let g (c : Spin (U \ S)) := H (amalgam a c) (amalgam b c)
  change (∑ i : Spin (T \ S), ∑ c : Spin (U \ T), f (i,c)) = ∑ c, g c
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (joinOutside hST hTU) f g
  rintro ⟨p,q⟩
  dsimp only [f,g]
  rw [joinOutside_coherent hST hTU, joinOutside_coherent hST hTU]

#print axioms sectorAverage_tower
end PlatypusSectorAverage
