module
public import PlatypusTwoSiteTransport

@[expose] public section
namespace PlatypusComplementBasis
open Matrix PlatypusFrenkelMidpoint PlatypusPauliBlocks PlatypusOneSiteBudget
open PlatypusUnitaryEntropy PlatypusTraceExpVariational PlatypusInertiaResolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restLift (U : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  blockDiagonal (fun _ : Bool => U)

theorem restLift_unitary {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) :
    (restLift U)ᴴ * restLift U = 1 := by
  unfold restLift
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [hu]
  exact blockDiagonal_one

omit [DecidableEq ι] in
theorem sandwich_blocks (U : Matrix ι ι ℂ) (M : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) :
    siteBlocks (restLift U * M * (restLift U)ᴴ) b = U * siteBlocks M b * Uᴴ := by
  unfold restLift
  rw [blockDiagonal_conjTranspose]
  have hright (X : Matrix (ι × Bool) (ι × Bool) ℂ) (Y : Matrix ι ι ℂ) :
      siteBlocks (X * blockDiagonal (fun _ : Bool => Y)) b = siteBlocks X b * Y := by
    ext i j
    simp only [siteBlocks, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    cases b <;> simp [blockDiagonal_apply]
  have hleft (X : Matrix (ι × Bool) (ι × Bool) ℂ) (Y : Matrix ι ι ℂ) :
      siteBlocks (blockDiagonal (fun _ : Bool => Y) * X) b = Y * siteBlocks X b := by
    ext i j
    simp only [siteBlocks, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    cases b <;> simp [blockDiagonal_apply]
  rw [hright, hleft]

theorem siteGeom_complement_unitary {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.IsHermitian) {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) :
    let V := restLift U
    siteGeom (conjugate_herm (U := V) hA) = siteGeom hA := by
  dsimp only
  have hv := restLift_unitary hu
  have hv' := mul_eq_one_comm.mp hv
  have he : siteLogAvg (conjugate_herm (U := restLift U) hA) =
      U * siteLogAvg hA * Uᴴ := by
    unfold siteLogAvg
    rw [spectral_conjugation hA _ _ hv hv']
    dsimp only
    rw [sandwich_blocks,sandwich_blocks]
    simp only [PlatypusFrenkelMidpoint.midpoint, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_add, Matrix.add_mul]
  unfold siteGeom
  have ht := traceExp_congr (siteLogAvg_herm (conjugate_herm (U := restLift U) hA))
    (conjugate_herm (U := U) (siteLogAvg_herm hA)) he
  rw [ht]
  exact congrArg Complex.re (trace_exp_unitary _ _ hu (mul_eq_one_comm.mp hu))

#print axioms siteGeom_complement_unitary
end PlatypusComplementBasis
