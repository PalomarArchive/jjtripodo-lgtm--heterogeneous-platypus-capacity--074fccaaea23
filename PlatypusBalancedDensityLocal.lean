module
public import PlatypusBalancedLift
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section
namespace PlatypusBalancedDensityLocal
open Matrix Finset PlatypusLocalBasis PlatypusBalancedLift PlatypusBalancedQubit
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def branch (A : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) : Matrix ι ι ℂ :=
  A.submatrix (fun i => (i,b)) (fun i => (i,b))

omit [DecidableEq ι] in
theorem branch_trace (A : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) :
    (branch A b).trace = siteMarginal A b b := rfl

theorem balanced_density_local {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.PosDef) (htr : A.trace = 1) :
    ∃ V : Matrix Bool Bool ℂ, Vᴴ * V = 1 ∧
      let U : Matrix (ι × Bool) (ι × Bool) ℂ := localLift V
      let B := U*A*Uᴴ
      B.PosDef ∧ B.trace = 1 ∧
        ∀ b, (branch B b).trace = (1/2 : ℂ) ∧ ((2 : ℝ) • branch B b).PosDef ∧ ((2 : ℝ) • branch B b).trace = 1 := by
  obtain ⟨V, hv, hhalf⟩ := exists_balanced_unitary (siteMarginal A) (margHermitian hA.isHermitian)
  let U : Matrix (ι × Bool) (ι × Bool) ℂ := localLift V
  have hu : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [lift_star, lift_mul, hv, lift_one]
  have hu' : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  let B := U*A*Uᴴ
  have hB : B.PosDef := by
    let u : (Matrix (ι × Bool) (ι × Bool) ℂ)ˣ := ⟨U,Uᴴ,hu',hu⟩
    have h : IsUnit U := ⟨u,rfl⟩
    change (U*A*Uᴴ).PosDef
    rw [← Matrix.star_eq_conjTranspose,h.posDef_star_right_conjugate_iff]
    exact hA
  have hBt : B.trace = 1 := by
    change (U * A * Uᴴ).trace = 1
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, htr]
  refine ⟨V, hv, hB, hBt, ?_⟩
  intro b
  have hbd : (branch B b).PosDef :=
    hB.submatrix (fun _ _ e => congrArg Prod.fst e)

  have hb : siteMarginal B b b = (1/2 : ℂ) := by
    change siteMarginal (localLift V * A * (localLift V)ᴴ) b b = _
    rw [siteMarginal_covariant, hhalf, margTrace, htr, mul_one]
  refine ⟨(branch_trace B b).trans hb, hbd.smul (by norm_num), ?_⟩
  rw [Matrix.trace_smul, branch_trace, hb]
  norm_num [Algebra.smul_def]
#print axioms balanced_density_local
end PlatypusBalancedDensityLocal
