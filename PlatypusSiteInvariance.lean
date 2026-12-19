module
public import PlatypusBalancedDensity
public import PlatypusOneSiteBudget

@[expose] public section
namespace PlatypusSiteInvariance
open Matrix Finset PlatypusLocalBasis PlatypusBalancedLift
open PlatypusOneSiteBudget PlatypusUnitaryEntropy PlatypusFrenkelMidpoint
open PlatypusPauliBlocks PlatypusMatrixLogWeights PlatypusTraceExpVariational

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def fiber (A : Matrix (ι × Bool) (ι × Bool) ℂ) (i j : ι) : Matrix Bool Bool ℂ :=
  fun b c => A (i,b) (j,c)

theorem fiber_conjugation (U : Matrix Bool Bool ℂ)
    (A : Matrix (ι × Bool) (ι × Bool) ℂ) (i j : ι) :
    fiber (localLift U * A * (localLift U)ᴴ) i j = U * fiber A i j * Uᴴ := by
  ext b c
  rw [lift_star]
  change (localLift U * A * localLift Uᴴ : Matrix (ι × Bool) (ι × Bool) ℂ) (i,b) (j,c) = _
  rw [lift_right]
  simp_rw [lift_left]
  simp only [Matrix.mul_apply, fiber]

theorem blocks_add_invariant (U : Matrix Bool Bool ℂ) (hu : Uᴴ * U = 1)
    (A : Matrix (ι × Bool) (ι × Bool) ℂ) :
    let B := localLift U * A * (localLift U)ᴴ
    siteBlocks B false + siteBlocks B true = siteBlocks A false + siteBlocks A true := by
  dsimp only
  ext i j
  have h := congrArg Matrix.trace (fiber_conjugation U A i j)
  rw [trace_conjugation _ _ hu] at h
  simpa only [Matrix.trace, Matrix.diag, fiber, Fintype.sum_bool, add_comm,
    Matrix.add_apply, siteBlocks] using h

theorem siteLogAvg_invariant {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (U : Matrix Bool Bool ℂ) (hu : Uᴴ * U = 1) (hA : A.IsHermitian)
    (hB : (localLift U * A * (localLift U)ᴴ).IsHermitian) :
    siteLogAvg hB = siteLogAvg hA := by
  have hU : (localLift U : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ * localLift U = 1 := by
    rw [lift_star,lift_mul,hu,lift_one]
  have hU' := mul_eq_one_comm.mp hU
  unfold siteLogAvg PlatypusFrenkelMidpoint.midpoint
  rw [spectral_conjugation hA hB _ hU hU']
  dsimp only
  rw [blocks_add_invariant U hu]

theorem siteGeom_invariant {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (U : Matrix Bool Bool ℂ) (hu : Uᴴ * U = 1) (hA : A.IsHermitian)
    (hB : (localLift U * A * (localLift U)ᴴ).IsHermitian) :
    siteGeom hB = siteGeom hA := by
  unfold siteGeom
  have he := siteLogAvg_invariant U hu hA hB
  have hx {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X = Y) :
      matExp hX = matExp hY := by subst Y; rfl
  rw [hx _ _ he]

#print axioms siteLogAvg_invariant
#print axioms siteGeom_invariant
end PlatypusSiteInvariance
