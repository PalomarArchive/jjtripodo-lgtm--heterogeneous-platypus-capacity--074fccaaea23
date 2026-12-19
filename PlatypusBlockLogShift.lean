module
public import PlatypusBudgetInduction
public import PlatypusUnitaryPinchDPI

@[expose] public section
namespace PlatypusBlockLogShift
open Matrix Finset
open PlatypusBlockEntropy PlatypusInertiaResolvent PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusGibbsDensity
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem log_scale_pd {A : Matrix ι ι ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0<c) :
    spectralMatrix (smul_hermitian hA.isHermitian c) Real.log =
      spectralMatrix hA.isHermitian Real.log + (Real.log c : ℂ) • 1 := by
  rw [scalar_matrix_spectral hA.isHermitian c Real.log]
  have hEq : spectralMatrix hA.isHermitian (fun x => Real.log (c*x)) =
      spectralMatrix hA.isHermitian (fun x => Real.log x + (fun _ : ℝ => Real.log c) x) := by
    unfold spectralMatrix
    congr 1
    funext i
    dsimp only
    rw [Real.log_mul hc.ne' (hA.eigenvalues_pos i).ne',add_comm]
  rw [hEq,spectralMatrix_add,spectralMatrix_const]

theorem log_balanced_blocks (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    let B := fun k => ((1/2 : ℝ) : ℂ) • A k
    let hB := fun k => smul_hermitian (hA k).isHermitian (1/2)
    spectralMatrix (block_hermitian B hB) Real.log =
      blockDiagonal (fun k => spectralMatrix (hA k).isHermitian Real.log - (Real.log 2 : ℂ) • 1) := by
  dsimp only
  rw [spectral_block (fun k => ((1/2 : ℝ) : ℂ) • A k) (fun k => smul_hermitian (hA k).isHermitian (1/2)) Real.log]
  apply congrArg blockDiagonal
  funext k
  rw [log_scale_pd (hA k) (by norm_num : (0:ℝ)<1/2),one_div,Real.log_inv]
  push_cast
  rw [neg_smul,sub_eq_add_neg]

theorem expShift_balanced {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hK : (H-(Real.log 2 : ℂ) • 1).IsHermitian) :
    matExp hK = (1/2 : ℂ) • matExp hH := by
  have hE : H + ((-Real.log 2 : ℝ) : ℂ) • 1 = H-(Real.log 2 : ℂ) • 1 := by
    push_cast
    rw [neg_smul,sub_eq_add_neg]
  let hK' : (H+((-Real.log 2 : ℝ) : ℂ) • 1).IsHermitian := hE.symm ▸ hK
  have h := exp_shift hH (-Real.log 2) hK'
  have hc {A B : Matrix ι ι ℂ} (ha : A.IsHermitian) (hb : B.IsHermitian)
      (he : A=B) : matExp ha=matExp hb := by subst B; rfl
  have he : matExp hK' = matExp hK := hc hK' hK hE
  rw [← he,h,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [one_div]

#print axioms log_balanced_blocks
#print axioms expShift_balanced
end PlatypusBlockLogShift
