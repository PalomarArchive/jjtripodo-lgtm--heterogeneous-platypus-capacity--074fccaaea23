module
public import PlatypusSectorAverage

@[expose] public section
namespace PlatypusSectorErase
open Matrix Finset PlatypusSectorAverage PlatypusThermalSite
open PlatypusFrenkelMidpoint PlatypusPauliBlocks PlatypusConcreteBudget
variable {ι : Type*} [DecidableEq ι]

def spinSingleton (i : ι) : Bool ≃ Spin ({i} : Finset ι) where
  toFun b := fun _ => b
  invFun f := f ⟨i,Finset.mem_singleton_self i⟩
  left_inv _ := rfl
  right_inv f := by
    funext x
    apply congrArg f
    exact Subtype.ext (Finset.mem_singleton.mp x.2).symm

def eraseBit {S : Finset ι} {i : ι} (hi : i ∈ S) : Bool ≃ Spin (S \ S.erase i) :=
  (spinSingleton i).trans (reSpin (Finset.sdiff_erase_self hi).symm)

theorem eraseBit_apply {S : Finset ι} {i : ι} (hi : i ∈ S) (b : Bool) (j : {j // j ∈ S \ S.erase i}) :
    eraseBit hi b j = b := by
  have hj : j.1 ∈ ({i} : Finset ι) := (Finset.sdiff_erase_self hi) ▸ j.2
  exact reSpin_apply (Finset.sdiff_erase_self hi).symm ((spinSingleton i) b) j.1 hj j.2

def packErase {S : Finset ι} {i : ι} (hi : i ∈ S) : (Spin (S.erase i) × Bool) ≃ Spin S :=
  (Equiv.prodCongr (Equiv.refl _) (eraseBit hi)).trans (splitSpin (Finset.erase_subset i S))

theorem packErase_apply {S : Finset ι} {i : ι} (hi : i ∈ S) (x : Spin (S.erase i)) (b : Bool)
    (j : {j // j ∈ S}) : packErase hi (x,b) j =
      if hj : j.1 ∈ S.erase i then x ⟨j.1,hj⟩ else b := by
  change amalgam x (eraseBit hi b) j = _
  unfold amalgam
  split
  · rfl
  · exact eraseBit_apply hi b _

theorem sectorAverage_erase {S : Finset ι} {i : ι} (hi : i ∈ S)
    (H : Matrix (Spin S) (Spin S) ℂ) :
    sectorAverage (S := S.erase i) H =
       siteAverage (H.submatrix (packErase hi) (packErase hi)) := by
  ext a b
  unfold sectorAverage
  have hc : Fintype.card (Spin (S \ S.erase i)) = 2 :=
    (Fintype.card_congr (eraseBit hi).symm).trans Fintype.card_bool
  rw [hc]
  let f (c : Spin (S \ S.erase i)) := H (amalgam a c) (amalgam b c)
  have he : (∑ c, f c) = ∑ c : Bool, f (eraseBit hi c) :=
    (Fintype.sum_equiv (eraseBit hi) (fun b => f (eraseBit hi b)) f (fun _ => rfl)).symm
  change (∑ c, f c) / (2 : ℂ) = _
  rw [he, Fintype.sum_bool]
  simp [f, siteAverage, PlatypusFrenkelMidpoint.midpoint, siteBlocks, packErase,
    splitSpin, Matrix.smul_apply, smul_eq_mul, add_comm]
  ring

theorem sectorAverage_remove {S U : Finset ι} (hSU : S ⊆ U) {i : ι} (hi : i ∈ S)
    (H : Matrix (Spin U) (Spin U) ℂ) :
    sectorAverage (S := S.erase i) H =
       siteAverage ((sectorAverage (S := S) H).submatrix (packErase hi) (packErase hi)) := by
  rw [← sectorAverage_tower (Finset.erase_subset i S) hSU, sectorAverage_erase hi]

#print axioms sectorAverage_remove
end PlatypusSectorErase
