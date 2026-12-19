module
public import PlatypusBlockLogShift
@[expose] public section
namespace PlatypusBlockRelativeEntropy
open Matrix Finset PlatypusBlockEntropy PlatypusBlockLogShift
open PlatypusFrenkelEntropy PlatypusInertiaResolvent PlatypusMatrixLogWeights
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem relEntropy_block (A B : κ → Matrix ι ι ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hB : ∀ k, (B k).IsHermitian) :
    entropyDifference (blockDiagonal A) (blockDiagonal B)
      (block_hermitian A hA) (block_hermitian B hB) =
        ∑ k, entropyDifference (A k) (B k) (hA k) (hB k) := by
  unfold entropyDifference
  rw [spectral_block A hA, spectral_block B hB]
  rw [← blockDiagonal_mul, ← blockDiagonal_mul, trace_blockDiagonal, trace_blockDiagonal,
    Complex.re_sum, Complex.re_sum, sum_sub_distrib]

omit [Fintype κ] [DecidableEq κ] in
theorem relEntropy_scale_pd {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 < c) :
    entropyDifference ((c : ℂ) • A) ((c : ℂ) • B)
      (smul_hermitian hA.isHermitian c) (smul_hermitian hB.isHermitian c) =
        c * entropyDifference A B hA.isHermitian hB.isHermitian := by
  unfold entropyDifference
  rw [log_scale_pd hA hc, log_scale_pd hB hc]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]
  ring

#print axioms relEntropy_block
#print axioms relEntropy_scale_pd
end PlatypusBlockRelativeEntropy
