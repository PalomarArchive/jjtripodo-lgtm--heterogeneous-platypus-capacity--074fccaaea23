module
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
namespace PlatypusLocalBasis
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def localLift (U : Matrix Bool Bool ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  fun i j => if i.1 = j.1 then U i.2 j.2 else 0

def siteMarginal (A : Matrix (ι × Bool) (ι × Bool) ℂ) : Matrix Bool Bool ℂ :=
  fun b c => ∑ i, A (i,b) (i,c)

theorem lift_left (U : Matrix Bool Bool ℂ) (A : Matrix (ι × Bool) (ι × Bool) ℂ)
    (i j : ι) (b c : Bool) :
    (localLift U * A : Matrix (ι × Bool) (ι × Bool) ℂ) (i,b) (j,c) =
      ∑ d : Bool, U b d * A (i,d) (j,c) := by
  classical
  simp [Matrix.mul_apply, Fintype.sum_prod_type, localLift, ite_mul]

theorem lift_right (U : Matrix Bool Bool ℂ) (A : Matrix (ι × Bool) (ι × Bool) ℂ)
    (i j : ι) (b c : Bool) :
    (A * localLift U : Matrix (ι × Bool) (ι × Bool) ℂ) (i,b) (j,c) =
      ∑ d : Bool, A (i,b) (j,d) * U d c := by
  classical
  simp [Matrix.mul_apply, Fintype.sum_prod_type, localLift, mul_ite]

omit [Fintype ι] in
theorem lift_star (U : Matrix Bool Bool ℂ) :
    (localLift U : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ = localLift Uᴴ := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i=j
  · subst j; simp [localLift, Matrix.conjTranspose_apply]
  · simp [localLift, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem siteMarginal_covariant (U : Matrix Bool Bool ℂ)
    (A : Matrix (ι × Bool) (ι × Bool) ℂ) :
    siteMarginal (localLift U * A * (localLift U)ᴴ) =
      U * siteMarginal A * Uᴴ := by
  ext b c
  simp only [lift_star,siteMarginal,lift_right,lift_left]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  funext d
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  rfl

#print axioms siteMarginal_covariant
end PlatypusLocalBasis
