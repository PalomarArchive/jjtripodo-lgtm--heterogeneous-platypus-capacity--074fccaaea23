module
public import PlatypusBinaryPinchBound

@[expose] public section
namespace PlatypusBlockEntropy
open Matrix Finset PlatypusUnitaryEntropy PlatypusMatrixLogWeights PlatypusSpectralComposition
open PlatypusDiagonalFunctional PlatypusTraceExpVariational PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem block_hermitian (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) :
    (blockDiagonal A).IsHermitian :=
  Matrix.isHermitian_blockDiagonal_iff.mpr hA

theorem spectral_block (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) (g : ℝ → ℝ) :
    spectralMatrix (block_hermitian A hA) g = blockDiagonal (fun k => spectralMatrix (hA k) g) := by
  let U : κ → Matrix ι ι ℂ := fun k => (hA k).eigenvectorUnitary
  let P : ι × κ → ℝ := fun x => (hA x.2).eigenvalues x.1
  let W := blockDiagonal U
  have hU : Wᴴ*W = 1 := by
    unfold W
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    simp only [U,star_left]
    exact blockDiagonal_one
  have hU' : W*Wᴴ = 1 := by
    unfold W
    rw [blockDiagonal_conjTranspose,← blockDiagonal_mul]
    simp only [U,star_right]
    exact blockDiagonal_one
  have hb (f : ℝ → ℝ) :
      blockDiagonal (fun k => spectralMatrix (hA k) f) = W*rd (f ∘ P)*Wᴴ := by
    have hd : rd (f ∘ P) = blockDiagonal (fun k => rd (f ∘ (hA k).eigenvalues)) := by
      unfold rd
      rw [blockDiagonal_diagonal]
      rfl
    rw [hd]
    dsimp only [W]
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul,← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext (fun k => form_eq (hA k) f))
  have he : blockDiagonal A = W*rd P*Wᴴ := by
    exact (show blockDiagonal (fun k => spectralMatrix (hA k) id) = W*rd P*Wᴴ by exact hb id) |> fun h => by simpa only [spectralMatrix_id] using h
  rw [spectral_of_form _ P g he hU hU',hb]

theorem block_trace_exp (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) :
    (matExp (block_hermitian A hA)).trace = ∑ k, (matExp (hA k)).trace := by
  unfold matExp
  rw [spectral_block A hA Real.exp,trace_blockDiagonal]

theorem block_entropy (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).IsHermitian) :
    matEntropy (block_hermitian A hA) = ∑ k, matEntropy (hA k) := by
  unfold matEntropy
  rw [spectral_block,← blockDiagonal_mul,trace_blockDiagonal,Complex.re_sum,Finset.sum_neg_distrib]

theorem scalar_matrix_spectral {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    spectralMatrix (smul_hermitian hA c) f = spectralMatrix hA (fun x => f (c*x)) := by
  have he : spectralMatrix hA (fun x => c*x) = (c:ℂ) • A := by
    change spectralMatrix hA (fun x => (fun _ : ℝ => c) x * id x) = _
    rw [← spectralMatrix_mul,spectralMatrix_const,spectralMatrix_id,Matrix.smul_mul,one_mul]
  let hh : (spectralMatrix hA (fun x => c*x)).IsHermitian := he.symm ▸ smul_hermitian hA c
  have hs : (⟨_,hh⟩ : { M : Matrix ι ι ℂ // M.IsHermitian }) = ⟨_,smul_hermitian hA c⟩ := Subtype.ext he
  have h := congrArg (fun (x : { M : Matrix ι ι ℂ // M.IsHermitian }) => spectralMatrix x.2 f) hs
  exact h.symm.trans (spectral_comp hA (fun x => c*x) f hh)

theorem entropy_scale {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    matEntropy (smul_hermitian hA c) = c*matEntropy hA-c*Real.log c*A.trace.re := by
  unfold matEntropy
  rw [scalar_matrix_spectral hA c Real.log, Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rw [trace_spectralMatrix A hA,trace_spectralMatrix A hA]
  have hTerm (i : ι) : spectralWeight A hA i*Real.log (c*hA.eigenvalues i) =
      spectralWeight A hA i*Real.log c+spectralWeight A hA i*Real.log (hA.eigenvalues i) := by
    by_cases hz : hA.eigenvalues i = 0
    · rw [spectralWeight_self_eq,hz]
      ring
    · rw [Real.log_mul hc.ne' hz]
      ring
  have hs : (∑ i, Real.log (c*hA.eigenvalues i)*spectralWeight A hA i) =
      Real.log c*A.trace.re + (∑ i, Real.log (hA.eigenvalues i)*spectralWeight A hA i) := by
    have hSum : (∑ i, spectralWeight A hA i) = A.trace.re := by
      rw [hA.trace_eq_sum_eigenvalues,Complex.re_sum]
      simp only [spectralWeight_self_eq,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re]
    rw [← hSum,Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by linarith [hTerm i])
  rw [hs]
  ring

#print axioms spectral_block
#print axioms block_entropy
#print axioms entropy_scale
end PlatypusBlockEntropy
