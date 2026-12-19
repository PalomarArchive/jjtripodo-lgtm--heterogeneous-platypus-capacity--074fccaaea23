module
public import PlatypusSurvivingPinch

@[expose] public section
namespace PlatypusSurvivingBlocks
open Matrix PlatypusBlockEntropy PlatypusBlockLogShift PlatypusInertiaResolvent
open PlatypusSpectralComposition PlatypusDiagonalFunctional PlatypusMatrixLogWeights
open PlatypusUnitaryEntropy PlatypusTraceExpVariational PlatypusOneSiteBudget PlatypusPauliBlocks
open PlatypusFrenkelMidpoint
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem spectral_reindex {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : κ ≃ ι)
    (hB : (A.submatrix e e).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix hB f = (spectralMatrix hA f).submatrix e e := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V := U.submatrix e e
  have hu : Uᴴ * U = 1 := star_left hA
  have hu' : U * Uᴴ = 1 := star_right hA
  have hv : Vᴴ * V = 1 := by
    change Uᴴ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hu, submatrix_one_equiv]
  have hv' : V * Vᴴ = 1 := by
    change U.submatrix e e * Uᴴ.submatrix e e = 1
    rw [submatrix_mul_equiv, hu', submatrix_one_equiv]
  have hz (g : ℝ → ℝ) : rd (g ∘ hA.eigenvalues ∘ e) = (rd (g ∘ hA.eigenvalues)).submatrix e e := by
    symm
    exact submatrix_diagonal_equiv _ e
  have he : A.submatrix e e = V * rd (hA.eigenvalues ∘ e) * Vᴴ := by
    conv_lhs => rw [← spectralMatrix_id hA, form_eq hA id]
    change (U * rd (id ∘ hA.eigenvalues) * Uᴴ).submatrix e e =
      U.submatrix e e * rd (id ∘ hA.eigenvalues ∘ e) * Uᴴ.submatrix e e
    rw [hz, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [spectral_of_form hB _ f he hv hv', form_eq hA f]
  change U.submatrix e e * rd (f ∘ hA.eigenvalues ∘ e) * Uᴴ.submatrix e e = _
  rw [hz, submatrix_mul_equiv, submatrix_mul_equiv]

omit [Fintype κ] [DecidableEq κ] in
def swapSites : ((ι × Bool) × Bool) ≃ ((ι × Bool) × Bool) where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv := by rintro ⟨⟨i,b⟩,c⟩; rfl
  right_inv := by rintro ⟨⟨i,b⟩,c⟩; rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem blocks_swapped (L : Bool → Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) :
    siteBlocks ((blockDiagonal L).submatrix swapSites swapSites) b =
      blockDiagonal (fun c => siteBlocks (L c) b) := by
  ext ⟨i,c⟩ ⟨k,d⟩
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem geom_balanced_blocks (B : Bool → Matrix (ι × Bool) (ι × Bool) ℂ)
    (hB : ∀ c, (B c).PosDef)
    (hC : ((blockDiagonal (fun c => ((1/2 : ℝ) : ℂ) • B c)).submatrix
      swapSites swapSites).IsHermitian) :
    siteGeom hC = (siteGeom (hB false).isHermitian + siteGeom (hB true).isHermitian)/2 := by
  let H := fun c => siteLogAvg_herm (hB c).isHermitian
  let K := fun c => siteLogAvg (hB c).isHermitian - (Real.log 2 : ℂ) • (1 : Matrix ι ι ℂ)
  have hK (c : Bool) : (K c).IsHermitian :=
    (H c).sub (smul_hermitian Matrix.isHermitian_one (Real.log 2))
  have hLog : siteLogAvg hC = blockDiagonal K := by
    unfold siteLogAvg
    rw [spectral_reindex (block_hermitian _ (fun c => smul_hermitian (hB c).isHermitian (1/2))) _ hC,
      log_balanced_blocks B hB]
    dsimp only
    rw [blocks_swapped, blocks_swapped, block_midpoint]
    apply congrArg blockDiagonal
    funext c
    unfold K siteLogAvg
    have h1 (b : Bool) :
        siteBlocks (spectralMatrix (hB c).isHermitian Real.log - (Real.log 2 : ℂ) • 1) b =
          siteBlocks (spectralMatrix (hB c).isHermitian Real.log) b - (Real.log 2 : ℂ) • 1 := by
      ext i j
      simp [siteBlocks, Matrix.one_apply, Prod.ext_iff]
    rw [h1, h1]
    dsimp only
    ext i j
    simp [PlatypusFrenkelMidpoint.midpoint, Matrix.smul_apply, smul_eq_mul]
    ring
  let hc := siteLogAvg_herm hC
  have hEq : (matExp hc).trace.re = (matExp (block_hermitian K hK)).trace.re := traceExp_congr _ _ hLog
  unfold siteGeom
  rw [hEq, block_trace_exp K hK, Fintype.sum_bool]
  simp only [expShift_balanced (H _) (hK _), Matrix.trace_smul, smul_eq_mul, Complex.add_re]
  have hs (x : ℂ) : ((1/2 : ℂ) * x).re = x.re/2 := by
    have he : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.re_ofReal_mul]
    ring
  rw [hs, hs]
  unfold H
  ring

#print axioms geom_balanced_blocks
end PlatypusSurvivingBlocks
