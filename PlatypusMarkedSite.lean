module
public import PlatypusPowerTangent
@[expose] public section
namespace PlatypusMarkedSite
open Finset
variable {ι : Type*} [DecidableEq ι]

def markInsert :
    {p : Finset ι × ι // p.2 ∉ p.1} ≃ {p : Finset ι × ι // p.2 ∈ p.1} where
  toFun p := ⟨(insert p.1.2 p.1.1, p.1.2), mem_insert_self _ _⟩
  invFun p := ⟨(p.1.1.erase p.1.2, p.1.2), notMem_erase _ _⟩
  left_inv p := by
    apply Subtype.ext
    change ((insert p.1.2 p.1.1).erase p.1.2, p.1.2) = p.1
    rw [erase_insert p.2]
  right_inv p := by
    apply Subtype.ext
    change (insert p.1.2 (p.1.1.erase p.1.2), p.1.2) = p.1
    rw [insert_erase p.2]

theorem marked_exponent (n : ℕ) (p : {q : Finset ι × ι // q.2 ∉ q.1}) :
    n - p.1.1.card - 1 = n - (markInsert p).1.1.card := by
  change n - p.1.1.card - 1 = n - (insert p.1.2 p.1.1).card
  rw [card_insert_of_notMem p.2]
  omega

#print axioms markInsert
#print axioms marked_exponent
end PlatypusMarkedSite
