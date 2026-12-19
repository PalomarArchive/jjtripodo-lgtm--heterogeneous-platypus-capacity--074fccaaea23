module
public import PlatypusMatrixLogWeights

@[expose] public section
namespace PlatypusMatrixLogIntegral
open Matrix MeasureTheory Set PlatypusMatrixLogWeights
open scoped BigOperators ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem scalar_matrix_inv {C : Matrix ι ι ℂ} (hC : C.IsHermitian) {c s : ℝ}
    (hn : c+s ≠ 0) :
    (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹) =
      spectralMatrix hC (fun _ => (c+s)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  have he : (c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ) =
      spectralMatrix hC (fun _ => c+s) := by rw [spectralMatrix_const, Complex.ofReal_add, add_smul]
  rw [he, spectralMatrix_mul, mul_inv_cancel₀ hn, spectralMatrix_const]
  simp

noncomputable def traceDiff (A C : Matrix ι ι ℂ) (c s : ℝ) : ℝ :=
  (A * (C + (s : ℂ) • 1)⁻¹).trace.re -
    (A * (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).trace.re

theorem traceDiff_spectral (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {c s : ℝ} (hs : 0 < s) (hc : 0 < c) :
    traceDiff A C c s =
      ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i := by
  unfold traceDiff
  rw [shifted_inverse hC.isHermitian s (fun i => (add_pos (hC.eigenvalues_pos i) hs).ne'),
    scalar_matrix_inv hC.isHermitian (add_pos hc hs).ne', trace_spectralMatrix, trace_spectralMatrix,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_comm s, sub_mul]

/-- Positive-definite matrix spectral lift of the improper resolvent integral.
The left factor A need not commute with the matrix C. -/
theorem matrix_log_resolvent (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c) :
    (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  have hpoint : (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      ∫ s in Ioi (0:ℝ), ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) *
        spectralWeight A hC.isHermitian i := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact traceDiff_spectral A hC hs hc
  rw [hpoint, integral_finsetSum, trace_spectralMatrix]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_mul_const, PlatypusScalarResolvent.integral_resolvent_difference (hC.eigenvalues_pos i) (hme i)]
  · intro i _
    exact (PlatypusScalarResolvent.integrable_resolvent_difference (hC.eigenvalues_pos i) (hme i)).mul_const _

theorem traceDiff_spectral_psd (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c s : ℝ} (hs : 0 < s) (hc : 0 < c) :
    traceDiff A C c s =
      ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i := by
  unfold traceDiff
  rw [shifted_inverse hC.isHermitian s (fun i => (add_pos_of_nonneg_of_pos (hC.eigenvalues_nonneg i) hs).ne'),
    scalar_matrix_inv hC.isHermitian (add_pos hc hs).ne', trace_spectralMatrix, trace_spectralMatrix,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [add_comm s, sub_mul]

/-- Singular C allowed if the trace weights on its kernel vanish.
The integral never evaluates a matrix inverse at s=0. -/
theorem matrix_log_resolvent_supported (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  have hpoint : (∫ s in Ioi (0:ℝ), traceDiff A C c s) =
      ∫ s in Ioi (0:ℝ), ∑ i, ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) *
        spectralWeight A hC.isHermitian i := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    exact traceDiff_spectral_psd A hC hs hc
  rw [hpoint, integral_finsetSum, trace_spectralMatrix]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      rw [integral_mul_const, PlatypusScalarResolvent.integral_resolvent_difference hp (hme i)]
  · intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      exact (PlatypusScalarResolvent.integrable_resolvent_difference hp (hme i)).mul_const _

theorem matrix_log_resolvent_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hme : ∀ i, hA.isHermitian.eigenvalues i ≤ c) :
    (∫ s in Ioi (0:ℝ), traceDiff A A c s) =
      (A * spectralMatrix hA.isHermitian (fun x => Real.log c - Real.log x)).trace.re :=
  matrix_log_resolvent_supported A hA hc hme (fun i hz =>
    (spectralWeight_self_eq hA.isHermitian i).trans hz)

theorem traceDiff_integrable_supported (A : Matrix ι ι ℂ) {C : Matrix ι ι ℂ}
    (hC : C.PosSemidef) {c : ℝ} (hc : 0 < c) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    IntegrableOn (traceDiff A C c) (Ioi (0:ℝ)) := by
  have hh : IntegrableOn (fun s : ℝ => ∑ i,
      ((s+hC.isHermitian.eigenvalues i)⁻¹ - (s+c)⁻¹) * spectralWeight A hC.isHermitian i)
      (Ioi (0:ℝ)) := by
    apply integrable_finsetSum _
    intro i _
    by_cases h0 : hC.isHermitian.eigenvalues i = 0
    · simp [hz i h0]
    · have hp := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm h0)
      exact (PlatypusScalarResolvent.integrable_resolvent_difference hp (hme i)).mul_const _
  exact hh.congr ((ae_restrict_mem measurableSet_Ioi).mono
    (fun s hs => (traceDiff_spectral_psd A hC hs hc).symm))

theorem traceDiff_nonneg {A C : Matrix ι ι ℂ} (hA : A.PosSemidef) (hC : C.PosSemidef)
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c) :
    0 ≤ traceDiff A C c s := by
  rw [traceDiff_spectral_psd A hC hs hc]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg
    (sub_nonneg.mpr (inv_anti₀ (add_pos_of_pos_of_nonneg hs (hC.eigenvalues_nonneg i))
      (add_le_add_right (hme i) s))) (spectralWeight_nonneg hA hC.isHermitian i)

theorem trace_scalar_resolvent_nonneg {A C : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hC : C.IsHermitian) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    0 ≤ (A * (((c : ℂ) • 1 + (s : ℂ) • (1 : Matrix ι ι ℂ))⁻¹)).trace.re := by
  rw [scalar_matrix_inv hC (add_pos hc hs).ne', trace_spectralMatrix]
  exact Finset.sum_nonneg (fun i _ =>
    mul_nonneg (inv_nonneg.mpr (add_pos hc hs).le) (spectralWeight_nonneg hA hC i))

#print axioms traceDiff_integrable_supported
#print axioms traceDiff_nonneg
#print axioms matrix_log_resolvent_supported
#print axioms matrix_log_resolvent_self
#print axioms matrix_log_resolvent
end PlatypusMatrixLogIntegral
