module
public import PlatypusProductEntropy

@[expose] public section
namespace PlatypusDiagonalBound
open Matrix Finset PlatypusTraceExpVariational PlatypusDiagonalFunctional PlatypusProductEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagReal (X : Matrix ι ι ℂ) (i : ι) := (X i i).re

omit [DecidableEq ι] in
theorem trace_diagReal (X : Matrix ι ι ℂ) : X.trace.re = ∑ i, diagReal X i := by
  simp [Matrix.trace, Matrix.diag, diagReal]

theorem trace_mul_rd (X : Matrix ι ι ℂ) (p : ι → ℝ) :
    (X*rd p).trace.re = ∑ i, diagReal X i*p i := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, rd, diagReal, Complex.mul_re]

omit [Fintype ι] [DecidableEq ι] in
theorem diagReal_nonneg {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (i : ι) :
    0 ≤ diagReal X i :=
  (RCLike.nonneg_iff.mp (hX.diag_nonneg (i := i))).1

theorem exp_rd (p : ι → ℝ) :
    matExp (rd_herm p) = rd (fun i => Real.exp (p i)) :=
  spectral_diagonal p (rd_herm p) Real.exp

theorem entropy_le_diagonal {X : Matrix ι ι ℂ} (hX : X.PosSemidef) :
    matEntropy hX.isHermitian ≤ matEntropy (rd_herm (diagReal X)) := by
  rw [diagonal_entropy]
  let a := diagReal X
  have aux (ε : ℝ) (hε : 0 < ε) :
      matEntropy hX.isHermitian ≤ -(∑ i, a i * Real.log (a i)) + (Fintype.card ι : ℝ)*ε := by
    let p := fun i => Real.log (a i + ε)
    have h := exp_variational_upper (rd_herm p) hX
    rw [trace_mul_rd, trace_diagReal X, exp_rd, trace_diagReal] at h
    have hR : (∑ i, diagReal (rd (fun i => Real.exp (p i))) i) = (∑ i, a i) + (Fintype.card ι : ℝ)*ε := by
      have hf (i : ι) : diagReal (rd (fun i => Real.exp (p i))) i = a i + ε := by
        change ((rd (fun i => Real.exp (p i))) i i).re = _
        unfold rd
        rw [Matrix.diagonal_apply_eq, Complex.ofReal_re]
        exact Real.exp_log (add_pos_of_nonneg_of_pos (diagReal_nonneg hX i) hε)
      simp only [hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [hR] at h
    have hmon : (∑ i, a i * Real.log (a i)) ≤ ∑ i, a i * p i := by
      apply Finset.sum_le_sum
      intro i _
      have hi : 0 ≤ a i := diagReal_nonneg hX i
      rcases hi.eq_or_lt with hz | hp
      · rw [← hz]
        simp
      · apply mul_le_mul_of_nonneg_left _ hi
        exact Real.log_le_log hp (le_add_of_nonneg_right hε.le)
    change (∑ i, a i * p i) + matEntropy hX.isHermitian + (∑ i, a i) ≤ _ at h
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  let c : ℝ := (Fintype.card ι : ℝ) + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have h := aux (ε/c) (div_pos hε hc)
  have he : c*(ε/c) = ε := mul_div_cancel₀ ε hc.ne'
  change ((Fintype.card ι : ℝ)+1)*(ε/c) = ε at he
  linarith [div_nonneg hε.le hc.le]

#print axioms entropy_le_diagonal
end PlatypusDiagonalBound
