module
public import PlatypusMarkedSite
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace PlatypusMarkedSums
open Finset PlatypusMarkedSite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def miss (S : Finset ι) := Fintype.card ι - S.card

theorem sum_inside (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ S, f (S,i)) = ∑ p : {q : Finset ι × ι // q.2 ∈ q.1}, f p.1 := by
  have e : (Finset.univ : Finset {q : Finset ι × ι // q.2 ∈ q.1}) =
      (Finset.univ : Finset (Finset ι × ι)).subtype (fun q => q.2 ∈ q.1) := by ext; simp
  rw [e, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp

theorem sum_outside (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ (Finset.univ \ S), f (S,i)) =
      ∑ p : {q : Finset ι × ι // q.2 ∉ q.1}, f p.1 := by
  have e : (Finset.univ : Finset {q : Finset ι × ι // q.2 ∉ q.1}) =
      (Finset.univ : Finset (Finset ι × ι)).subtype (fun q => q.2 ∉ q.1) := by ext; simp
  rw [e, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp [Finset.sdiff_eq_filter, Finset.sum_filter]

theorem mark_sum (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ (Finset.univ \ S), f (S,i)) =
      ∑ S : Finset ι, ∑ i ∈ S, f (S.erase i,i) := by
  rw [sum_outside, sum_inside (fun p => f (p.1.erase p.2,p.2))]
  exact Fintype.sum_equiv markInsert _ _ (fun p => by
    change f p.1 = f ((insert p.1.2 p.1.1).erase p.1.2,p.1.2)
    rw [Finset.erase_insert p.2])

theorem marked_weight (w : ℝ) (T : Finset ι → ℝ) :
    (∑ S : Finset ι, (miss S : ℝ) * w ^ (miss S - 1) * T S) =
      ∑ S : Finset ι, ∑ i ∈ S, w ^ miss S * T (S.erase i) := by
  have hL : (∑ S : Finset ι, (miss S : ℝ) * w ^ (miss S - 1) * T S) =
      ∑ S : Finset ι, ∑ _i ∈ Finset.univ \ S, w ^ (miss S - 1) * T S := by
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    simp [miss, nsmul_eq_mul, mul_assoc]
  rw [hL, mark_sum (fun p => w ^ (miss p.1 - 1) * T p.1)]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro i hi
  have he : miss (S.erase i) - 1 = miss S := by
    unfold miss
    rw [Finset.card_erase_of_mem hi]
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  rw [he]

theorem marked_split (w c : ℝ) (T : Finset ι → ℝ) :
    (∑ S : Finset ι, (Fintype.card ι : ℝ) * c * w ^ miss S * T S) =
      ∑ S : Finset ι, w ^ miss S * (S.card * c * T S + c * w * ∑ i ∈ S, T (S.erase i)) := by
  have hL : (∑ S : Finset ι, (Fintype.card ι : ℝ) * c * w ^ miss S * T S) =
      (∑ S : Finset ι, w ^ miss S * (S.card * c * T S)) +
        (∑ S : Finset ι, ∑ _i ∈ Finset.univ \ S, c * w ^ miss S * T S) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    have h := Finset.card_le_univ S
    rw [nsmul_eq_mul, Finset.card_univ, Nat.cast_sub h]
    ring
  rw [hL, mark_sum (fun p => c * w ^ miss p.1 * T p.1), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_add]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : miss (S.erase i) = miss S + 1 := by
    have h := Finset.card_le_univ S
    unfold miss
    rw [Finset.card_erase_of_mem hi]
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  rw [he, pow_succ]
  ring

#print axioms marked_weight
#print axioms marked_split
end PlatypusMarkedSums
