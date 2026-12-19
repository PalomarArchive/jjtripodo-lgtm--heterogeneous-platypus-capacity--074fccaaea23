module
public import PlatypusMatrixLogIntegral

@[expose] public section
namespace PlatypusFrenkelCommonLog
open Matrix MeasureTheory Set PlatypusMatrixLogIntegral PlatypusMatrixLogWeights
open PlatypusInertiaResolvent PlatypusFrenkelFibers
open scoped ENNReal ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def hockey (A C : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (hC : C.IsHermitian) (t : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues

/-- The nonnegative common-majorant identity already equals a trace log.
Inputs may have a kernel, provided A has zero weight there. This is
before subtraction of the two majorants and the final Frenkel split. -/
theorem common_log_identity {A C : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 < c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef)
    (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    (∫⁻ t : ℝ, if 0 < t then
      ENNReal.ofReal (hockey A C hA.isHermitian hC.isHermitian t) -
      ENNReal.ofReal (hockey A ((c : ℂ) • 1) hA.isHermitian
        (smul_hermitian Matrix.isHermitian_one c) t) else 0) =
      ENNReal.ofReal ((A * spectralMatrix hC.isHermitian
        (fun x => Real.log c - Real.log x)).trace.re) := by
  unfold hockey
  rw [main_nonnegative_identity hA hC c hc0.le hc,
    ← matrix_log_resolvent_supported A hC hc0 hme hz]
  rw [ofReal_integral_eq_lintegral_ofReal (traceDiff_integrable_supported A hC hc0 hme hz)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun s hs => traceDiff_nonneg hA hC hc0 hs hme))]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · rw [ite_eq_left hs, Set.indicator_of_mem (show s ∈ Ioi (0:ℝ) from hs), traceDiff,
      ENNReal.ofReal_sub _ (trace_scalar_resolvent_nonneg hA hC.isHermitian hc0 hs)]
  · simp [hs, Set.indicator]

#print axioms common_log_identity
end PlatypusFrenkelCommonLog
