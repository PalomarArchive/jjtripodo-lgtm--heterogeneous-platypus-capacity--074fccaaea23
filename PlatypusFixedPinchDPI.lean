module
public import PlatypusBlockRelativeEntropy
@[expose] public section
namespace PlatypusFixedPinchDPI
open Matrix PlatypusFrenkelMidpoint PlatypusFrenkelEntropy PlatypusUnitaryPinchDPI
open PlatypusOneSiteBudget
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positive_pinch {A U : Matrix ι ι ℂ} (hA : A.PosDef) (hu : Uᴴ * U = 1) :
    (PlatypusFrenkelMidpoint.midpoint A (U*A*Uᴴ)).PosDef := by
  have h := hA.add (conjugate_pd hA hu (mul_eq_one_comm.mp hu))
  have hs := h.smul (by norm_num : (0:ℝ) < 1/2)
  convert hs using 1
  ext i j
  simp only [PlatypusFrenkelMidpoint.midpoint, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

theorem fixed_pinch_DPI {A B U : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hu : Uᴴ*U = 1) (he : U*A*Uᴴ = A) :
    entropyDifference A (PlatypusFrenkelMidpoint.midpoint B (U*B*Uᴴ))
      hA.isHermitian (positive_pinch hB hu).isHermitian ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have hA' := positive_pinch hA hu
  have hB' := positive_pinch hB hu
  have hs := relativeEntropy_unitary_pinch hu hA.posSemidef hB.posSemidef
    hA'.posSemidef hB'.posSemidef
    (fun i hi => False.elim ((hB.eigenvalues_pos i).ne' hi))
    (fun i hi => False.elim ((hB'.eigenvalues_pos i).ne' hi))
  have hEq : PlatypusFrenkelMidpoint.midpoint A (U*A*Uᴴ) = A := by
    rw [he]
    ext i j
    simp [PlatypusFrenkelMidpoint.midpoint, Matrix.smul_apply, smul_eq_mul]
    ring
  have hD {X Y Z : Matrix ι ι ℂ} {hX : X.IsHermitian} {hY : Y.IsHermitian}
      (hZ : Z.IsHermitian) (e : X = Y) :
      entropyDifference X Z hX hZ = entropyDifference Y Z hY hZ := by subst Y; rfl
  rw [hD _ hEq] at hs
  exact hs

#print axioms fixed_pinch_DPI
end PlatypusFixedPinchDPI
