module
public import PlatypusSectorErase

@[expose] public section
namespace PlatypusSectorBudget
open Matrix Finset PlatypusSectorAverage PlatypusSectorErase
open PlatypusConcreteBudget PlatypusTensorBudget PlatypusOneSiteBudget PlatypusTraceExpVariational
open PlatypusEntropyShape
open scoped ComplexOrder
variable {ι : Type*} [DecidableEq ι]

def spinRename {S : Finset ι} {n : ℕ} (e : Fin n ≃ {i // i ∈ S}) : Config n ≃ Spin S :=
  Equiv.arrowCongr e (Equiv.refl Bool)

noncomputable def eraseIndex {S : Finset ι} {n : ℕ}
    (e : Fin (n+1) ≃ {i // i ∈ S}) (j : Fin (n+1)) :
    Fin n ≃ {i // i ∈ S.erase (e j).1} :=
  Equiv.ofBijective (fun k => ⟨(e (j.succAbove k)).1, by
    refine Finset.mem_erase.mpr ⟨?_, (e (j.succAbove k)).2⟩
    intro he
    exact j.succAbove_ne k (e.injective (Subtype.ext he))⟩) (by
    constructor
    · intro k l he
      exact j.succAbove_right_injective (e.injective (Subtype.ext (congrArg (fun x : {i // i ∈ S.erase (e j).1} => x.1) he)))
    · intro i
      let p : {i // i ∈ S} := ⟨i.1,(Finset.mem_erase.mp i.2).2⟩
      have hp : j ≠ e.symm p := by
        intro he
        have he' := congrArg e he
        rw [e.apply_symm_apply] at he'
        exact (Finset.mem_erase.mp i.2).1 (congrArg Subtype.val he').symm
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hp.symm
      exact ⟨k,Subtype.ext (by dsimp only; rw [hk,e.apply_symm_apply])⟩)

theorem eraseIndex_val {S : Finset ι} {n : ℕ}
    (e : Fin (n+1) ≃ {i // i ∈ S}) (j : Fin (n+1)) (k : Fin n) :
    (eraseIndex e j k).1 = (e (j.succAbove k)).1 := rfl

theorem spin_pack_agree {S : Finset ι} {n : ℕ}
    (e : Fin (n+1) ≃ {i // i ∈ S}) (j : Fin (n+1)) (x : Config n) (b : Bool) :
    spinRename e (pack j (x,b)) =
      packErase (e j).2 (spinRename (eraseIndex e j) x,b) := by
  funext v
  obtain ⟨p,rfl⟩ := e.surjective v
  rw [packErase_apply,pack_apply]
  change (j.insertNth b x : Config (n+1)) (e.symm (e p)) = _
  rw [e.symm_apply_apply]
  by_cases hp : p = j
  · subst p
    rw [dite_eq_right (Finset.notMem_erase _ _)]
    exact @Fin.insertNth_apply_same n (fun _ => Bool) j b x
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hp
    have hm := (eraseIndex e j k).2
    rw [eraseIndex_val] at hm
    have hf : @Fin.insertNth n (fun _ => Bool) j b x (j.succAbove k) = x k :=
      @Fin.insertNth_apply_succAbove n (fun _ => Bool) j b x k
    rw [hf, dite_eq_left hm]
    change x k = x ((eraseIndex e j).symm ⟨(e (j.succAbove k)).1,hm⟩)
    have he : (⟨(e (j.succAbove k)).1,hm⟩ : {i // i ∈ S.erase (e j).1}) = eraseIndex e j k :=
      Subtype.ext (eraseIndex_val e j k).symm
    rw [he, (eraseIndex e j).symm_apply_apply]

noncomputable def geomOn {S : Finset ι} {A : Matrix (Spin S) (Spin S) ℂ}
    (hA : A.PosDef) (i : {i // i ∈ S}) :=
  siteGeom (hA.submatrix (packErase i.2).injective).isHermitian

theorem geom_on_config {S : Finset ι} {n : ℕ} (e : Fin (n+1) ≃ {i // i ∈ S})
    {A : Matrix (Spin S) (Spin S) ℂ} (hA : A.PosDef) (htr : A.trace = 1)
    (j : Fin (n+1)) :
    let M := A.submatrix (spinRename e) (spinRename e)
    let D : Density (n+1) := ⟨M, hA.submatrix (spinRename e).injective,
      (trace_reindex A (spinRename e)).trans htr⟩
    geom (n+1) D j = geomOn hA (e j) := by
  dsimp only
  let f := (spinRename (eraseIndex e j)).prodCongr (Equiv.refl Bool)
  let B := A.submatrix (packErase (e j).2) (packErase (e j).2)
  have hB := hA.submatrix (packErase (e j).2).injective
  have he : ((A.submatrix (spinRename e) (spinRename e)).submatrix (pack j) (pack j)) =
      B.submatrix f f := by
    ext ⟨x,b⟩ ⟨y,c⟩
    change A (spinRename e (pack j (x,b))) (spinRename e (pack j (y,c))) =
      A (packErase (e j).2 (spinRename (eraseIndex e j) x,b))
        (packErase (e j).2 (spinRename (eraseIndex e j) y,c))
    rw [spin_pack_agree,spin_pack_agree]
  change siteGeom _ = siteGeom hB.isHermitian
  rw [siteGeom_congr _ (hB.submatrix f.injective).isHermitian he]
  exact siteGeom_reindex_rest (spinRename (eraseIndex e j)) hB.isHermitian
    (hB.submatrix f.injective).isHermitian

theorem sector_entropy_budget {S : Finset ι} {A : Matrix (Spin S) (Spin S) ℂ}
    (hA : A.PosDef) (htr : A.trace = 1) :
    (∑ i : {i // i ∈ S}, cost (geomOn hA i)) ≤ matEntropy hA.isHermitian := by
  let n := Fintype.card {i // i ∈ S}
  have hmain (n : ℕ) (e : Fin n ≃ {i // i ∈ S}) :
      (∑ i : {i // i ∈ S}, cost (geomOn hA i)) ≤ matEntropy hA.isHermitian := by
    let M := A.submatrix (spinRename e) (spinRename e)
    let D : Density n := ⟨M, hA.submatrix (spinRename e).injective,
      (trace_reindex A (spinRename e)).trans htr⟩
    have hd := tensor_entropy_budget n D
    have he : entropy n D = matEntropy hA.isHermitian :=
      entropy_reindex hA.isHermitian (spinRename e) _
    rw [he] at hd
    have hs : (∑ i : Fin n, cost (geom n D i)) = ∑ i : {i // i ∈ S}, cost (geomOn hA i) := by
      apply Fintype.sum_equiv e
      intro i
      cases n with
      | zero => exact Fin.elim0 i
      | succ n => exact congrArg cost (geom_on_config e hA htr i)
    rwa [hs] at hd
  exact hmain n (Fintype.equivFin _).symm

#print axioms sector_entropy_budget
end PlatypusSectorBudget
