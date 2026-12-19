module
public import PlatypusLocalBasis
public import PlatypusBalancedQubit
@[expose] public section
namespace PlatypusBalancedLift
open Matrix Finset PlatypusLocalBasis PlatypusBalancedQubit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lift_mul (U V : Matrix Bool Bool ℂ) :
    (localLift (ι := ι) U * localLift V : Matrix (ι × Bool) (ι × Bool) ℂ) =
      localLift (U * V) := by
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [lift_left]
  by_cases h : i = j
  · simp [localLift, h, Matrix.mul_apply]
  · simp [localLift, h]

omit [Fintype ι] in
theorem lift_one : (localLift (ι := ι) (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i = j <;> simp [localLift, Matrix.one_apply, Prod.mk.injEq, h]

omit [DecidableEq ι] in
theorem margHermitian {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :
    (siteMarginal A).IsHermitian := by
  change (siteMarginal A)ᴴ = siteMarginal A
  ext b c
  simp only [Matrix.conjTranspose_apply, siteMarginal, star_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrFun (congrFun hA.eq (i,b)) (i,c)

omit [DecidableEq ι] in
theorem margTrace (A : Matrix (ι × Bool) (ι × Bool) ℂ) :
    (siteMarginal A).trace = A.trace := by
  simp only [Matrix.trace, Matrix.diag, siteMarginal, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem exists_balanced_lift {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.IsHermitian) (htr : A.trace = 1) :
    ∃ U : Matrix Bool Bool ℂ,
      (localLift U : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ * localLift U = 1 ∧
      ∀ b, (siteMarginal (localLift U * A * (localLift U)ᴴ)) b b = (1/2 : ℂ) := by
  obtain ⟨U, hu, hb⟩ := exists_balanced_unitary (siteMarginal A) (margHermitian hA)
  refine ⟨U, ?_, ?_⟩
  · rw [lift_star, lift_mul, hu, lift_one]
  · intro b
    rw [siteMarginal_covariant, hb, margTrace, htr, mul_one]

#print axioms exists_balanced_lift
end PlatypusBalancedLift
