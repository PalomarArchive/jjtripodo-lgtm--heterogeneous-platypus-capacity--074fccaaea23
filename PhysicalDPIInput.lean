module

public import PhysicalGibbsBlocks
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix
variable {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]

omit [PartialOrder R] [StarOrderedRing R] in
private theorem qForm_eq_dotProduct_mulVec
    {J : Type*} [Fintype J] (M : Matrix J J R) (z : J → R) :
    qForm M z = star z ⬝ᵥ (M *ᵥ z) := by
  simp [qForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

omit [DecidableEq ι] [StarOrderedRing R] in
theorem pureLift_posSemidef (W : Matrix ι ι R) (hW : W.PosSemidef) :
    (pureLift W).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    exact pureLift_hermitian W hW.isHermitian.apply i j
  · intro z
    rw [← qForm_eq_dotProduct_mulVec, pureLift_qForm, qForm_eq_dotProduct_mulVec]
    exact hW.dotProduct_mulVec_nonneg _

omit [Fintype ι] in
theorem liftEffect_posSemidef (P : Matrix Bool Bool R) (hP : P.PosSemidef) :
    (liftEffect (ι := ι) P).PosSemidef := by
  exact Matrix.PosSemidef.diagonal (fun i => hP.diag_nonneg (i := i.2))

omit [Fintype ι] in
theorem liftEffect_preservesEffect (P : Matrix Bool Bool R)
    (hP : P.PosSemidef ∧ (1-P).PosSemidef) :
    (liftEffect (ι := ι) P).PosSemidef ∧
      (1-liftEffect (ι := ι) P).PosSemidef := by
  refine ⟨liftEffect_posSemidef P hP.1, ?_⟩
  rw [← complement_liftEffect]
  exact liftEffect_posSemidef (1-P) hP.2

omit [DecidableEq ι] in
theorem measureSite_posSemidef [IsOrderedAddMonoid R]
    (M : Matrix (ι × Bool) (ι × Bool) R) (hM : M.PosSemidef) :
    (measureSite M).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro b
  exact Finset.sum_nonneg (fun i _ => hM.diag_nonneg (i := (i,b)))

omit [DecidableEq ι] in
theorem measureSite_posDef [NoZeroDivisors R] [Nontrivial R]
    [IsOrderedCancelAddMonoid R] [Nonempty ι]
    (M : Matrix (ι × Bool) (ι × Bool) R) (hM : M.PosDef) :
    (measureSite M).PosDef := by
  apply Matrix.PosDef.diagonal
  intro b
  exact Finset.sum_pos (fun i _ => hM.diag_pos (i := (i,b))) Finset.univ_nonempty

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.pureLift_posSemidef
#print axioms HeterogeneousPlatypus.liftEffect_posSemidef
#print axioms HeterogeneousPlatypus.liftEffect_preservesEffect
#print axioms HeterogeneousPlatypus.measureSite_posSemidef
#print axioms HeterogeneousPlatypus.measureSite_posDef

open scoped ComplexOrder
namespace HeterogeneousPlatypus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem measurement_DPI_inputs
    (W : Matrix ι ι ℂ) (hW : W.PosSemidef) (M : Matrix (ι × Bool) (ι × Bool) ℂ)
    (hM : M.PosDef) [Nonempty ι] :
    (pureLift W).PosSemidef ∧ (measureSite (pureLift W)).PosSemidef ∧
    (measureSite M).PosDef ∧ (measureSite (pureLift W)).trace = (pureLift W).trace ∧
    (∀ P : Matrix Bool Bool ℂ, P.PosSemidef ∧ (1-P).PosSemidef →
      let Q := liftEffect (ι := ι) P
      (Q.PosSemidef ∧ (1-Q).PosSemidef) ∧
      ((pureLift W) * Q).trace = (measureSite (pureLift W) * P).trace ∧
      (M * Q).trace = (measureSite M * P).trace) := by
  refine ⟨pureLift_posSemidef W hW, measureSite_posSemidef _ (pureLift_posSemidef W hW),
    measureSite_posDef M hM, measureSite_trace _, ?_⟩
  intro P hP
  exact ⟨liftEffect_preservesEffect P hP, measurement_pair _ _, measurement_pair _ _⟩

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.measurement_DPI_inputs
