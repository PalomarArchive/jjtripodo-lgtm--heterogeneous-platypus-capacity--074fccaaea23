module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix
variable {ι K : Type*} [Fintype ι] [Semiring K]

def opTrace {J : Type*} [Fintype J] (X : Matrix J J K) : K := ∑ i, X i i

def siteBlock (M : Matrix (ι × Bool) (ι × Bool) K) (b : Bool) : Matrix ι ι K :=
  fun i j => M (i,b) (j,b)

def pureLift (W : Matrix ι ι K) : Matrix (ι × Bool) (ι × Bool) K :=
  fun i j => if i.2 = false ∧ j.2 = false then W i.1 j.1 else 0

def measureSite (M : Matrix (ι × Bool) (ι × Bool) K) : Matrix Bool Bool K :=
  fun a b => if a=b then opTrace (siteBlock M a) else 0

def liftEffect [DecidableEq ι] (P : Matrix Bool Bool K) :
    Matrix (ι × Bool) (ι × Bool) K := fun i j => if i=j then P i.2 i.2 else 0

theorem pureLift_pair (W : Matrix ι ι K) (M : Matrix (ι × Bool) (ι × Bool) K) :
    opTrace (pureLift W * M) = opTrace (W * siteBlock M false) := by
  unfold opTrace
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, pureLift, siteBlock]
  simp

theorem pureLift_trace (W : Matrix ι ι K) : opTrace (pureLift W) = opTrace W := by
  simp [opTrace, pureLift, Fintype.sum_prod_type]

theorem measureSite_trace (M : Matrix (ι × Bool) (ι × Bool) K) :
    opTrace (measureSite M) = opTrace M := by
  simp [opTrace, Fintype.sum_prod_type, measureSite, siteBlock, Finset.sum_add_distrib, add_comm]

theorem measurement_pair [DecidableEq ι]
    (M : Matrix (ι × Bool) (ι × Bool) K) (P : Matrix Bool Bool K) :
    opTrace (M * liftEffect P) = opTrace (measureSite M * P) := by
  classical
  simp only [opTrace, Matrix.mul_apply, liftEffect, measureSite,
    mul_ite, mul_zero, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, siteBlock, Finset.sum_add_distrib, Finset.sum_mul]

def qForm {J : Type*} [Fintype J] [Star K] (M : Matrix J J K) (z : J → K) : K :=
  ∑ i, ∑ j, star (z i) * M i j * z j

theorem pureLift_qForm [Star K] (W : Matrix ι ι K) (z : ι × Bool → K) :
    qForm (pureLift W) z = qForm W (fun i => z (i,false)) := by
  unfold qForm
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, pureLift]
  simp

theorem liftEffect_qForm [DecidableEq ι] [Star K]
    (P : Matrix Bool Bool K) (z : ι × Bool → K) :
    qForm (liftEffect P) z = ∑ i, star (z i) * P i.2 i.2 * z i := by
  classical
  simp [qForm, liftEffect, mul_ite, ite_mul]

theorem pureLift_nonneg_qForm [Star K] [PartialOrder K]
    (W : Matrix ι ι K) (hW : ∀ x, 0 ≤ qForm W x) (z : ι × Bool → K) :
    0 ≤ qForm (pureLift W) z := by
  rw [pureLift_qForm]
  exact hW _

theorem liftEffect_nonneg_qForm [DecidableEq ι] [Star K] [PartialOrder K]
    [IsOrderedAddMonoid K]
    (P : Matrix Bool Bool K) (hP : ∀ b (w : K), 0 ≤ star w * P b b * w)
    (z : ι × Bool → K) : 0 ≤ qForm (liftEffect P) z := by
  rw [liftEffect_qForm]
  exact Finset.sum_nonneg (fun i _ => hP i.2 (z i))

omit [Fintype ι] in
theorem complement_liftEffect {R : Type*} [Ring R] [DecidableEq ι]
    (P : Matrix Bool Bool R) : liftEffect (ι := ι) (1-P) = 1-liftEffect P := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [liftEffect]
  · simp [liftEffect, h]

theorem measureSite_pureLift (W : Matrix ι ι K) :
    measureSite (pureLift W) = fun a b => if a = false ∧ b = false then opTrace W else 0 := by
  ext a b
  cases a <;> cases b <;> simp [measureSite, siteBlock, pureLift, opTrace]

omit [Fintype ι] in
theorem pureLift_hermitian [StarAddMonoid K] (W : Matrix ι ι K)
    (hW : ∀ i j, star (W j i) = W i j) (i j : ι × Bool) :
    star (pureLift W j i) = pureLift W i j := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  cases b <;> cases c <;> simp [pureLift, hW]

omit [Fintype ι] in
theorem liftEffect_hermitian [DecidableEq ι] [StarAddMonoid K]
    (P : Matrix Bool Bool K) (hP : ∀ b, star (P b b) = P b b) (i j : ι × Bool) :
    star (liftEffect P j i) = liftEffect P i j := by
  by_cases h : i = j
  · subst j
    simp [liftEffect, hP]
  · simp [liftEffect, h, Ne.symm h]

#print axioms pureLift_pair
#print axioms pureLift_trace
#print axioms measureSite_trace
#print axioms measurement_pair
#print axioms pureLift_qForm
#print axioms liftEffect_qForm
#print axioms pureLift_nonneg_qForm
#print axioms liftEffect_nonneg_qForm
#print axioms complement_liftEffect
#print axioms measureSite_pureLift
#print axioms pureLift_hermitian
#print axioms liftEffect_hermitian
end HeterogeneousPlatypus
