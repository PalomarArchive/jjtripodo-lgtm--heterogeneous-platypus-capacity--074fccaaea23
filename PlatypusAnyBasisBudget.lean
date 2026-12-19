module
public import PlatypusSiteInvariance
public import PlatypusBalancedDensityLocal
@[expose] public section
namespace PlatypusAnyBasisBudget
open Matrix PlatypusLocalBasis PlatypusBalancedLift PlatypusBalancedDensityLocal
open PlatypusOneSiteBudget PlatypusSiteInvariance PlatypusUnitaryEntropy
open PlatypusTraceExpVariational PlatypusEntropyShape PlatypusPauliBlocks
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem any_basis_budget {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.PosDef) (htr : A.trace = 1) :
    ∃ (V : Matrix Bool Bool ℂ) (_ : Vᴴ * V = 1)
      (R : Bool → Matrix ι ι ℂ) (hR : ∀ b, (R b).PosDef),
      (∀ b, (R b).trace = 1) ∧
      (∀ b, R b = (2 : ℝ) • branch (localLift V * A * (localLift V)ᴴ) b) ∧
      cost (siteGeom hA.isHermitian) ≤ matEntropy hA.isHermitian -
        (matEntropy (hR false).isHermitian + matEntropy (hR true).isHermitian) / 2 := by
  obtain ⟨V, hv, hB, hBt, hb⟩ := balanced_density_local hA htr
  let B := localLift V * A * (localLift V)ᴴ
  let R := fun b => (2 : ℝ) • branch B b
  have hR : ∀ b, (R b).PosDef := fun b => (hb b).2.1
  have hhalf : ∀ b, (siteBlocks B b).trace.re = 1/2 := by
    intro b
    have h := congrArg Complex.re (hb b).1
    change (siteBlocks B b).trace.re = _
    change (siteBlocks B b).trace.re = ((1/2 : ℂ)).re at h
    norm_num at h
    exact h
  have hg := siteGeom_invariant V hv hA.isHermitian hB.isHermitian
  have hU : (localLift V : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ * localLift V = 1 := by
    rw [lift_star, lift_mul, hv, lift_one]
  have hE := entropy_unitary hA.isHermitian hB.isHermitian hU (mul_eq_one_comm.mp hU)
  have h := local_entropy_budget hB hBt hhalf
  dsimp only at h
  rw [hg, hE] at h
  refine ⟨V, hv, R, hR, fun b => (hb b).2.2, fun _ => rfl, ?_⟩
  have hEq (b : Bool) : R b = ((2:ℝ) : ℂ) • siteBlocks B b := by
    ext i j
    change (2 : ℝ) • B (i,b) (j,b) = ((2:ℝ) : ℂ) • B (i,b) (j,b)
    rw [Complex.real_smul, smul_eq_mul]
  have hEnt {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (he : X = Y) :
      matEntropy hX = matEntropy hY := by subst Y; rfl
  rw [hEnt (hR false).isHermitian _ (hEq false), hEnt (hR true).isHermitian _ (hEq true)]
  exact h

#print axioms any_basis_budget
end PlatypusAnyBasisBudget
