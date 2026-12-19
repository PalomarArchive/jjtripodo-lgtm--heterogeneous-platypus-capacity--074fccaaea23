module
public import PlatypusLayerCakeIntegral
public import PlatypusHermitianTesting
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Basic.ENNReal.BigOperators

@[expose] public section
namespace PlatypusSpectralMeasure
open Set MeasureTheory Matrix
open scoped ENNReal BigOperators
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem threshold_lintegral (e : ι → ℝ) (a : ℝ) :
    (∫⁻ t, PlatypusLayerCakeIntegral.thresholdCount e a t) =
      ENNReal.ofReal (PlatypusLayerCakeFinite.shifted e a) := by
  rw [PlatypusLayerCakeIntegral.integral_eq_sum_positive_parts volume e a
    (fun _ => measurableSet_Ioo) (fun _ => Real.volume_Ioo)]
  unfold PlatypusLayerCakeFinite.shifted PlatypusTestingCurve.posTrace
  exact (ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left 0 _)).symm

/-- For every Hermitian pencil, the maximum over all effects equals the
Lebesgue integral of its positive spectral counting function. -/
theorem hermitian_curve_lintegral {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    (∫⁻ x, PlatypusLayerCakeIntegral.thresholdCount
      (PlatypusHermitianTesting.hermitian_pencil hA hB t).eigenvalues 0 x) =
      ENNReal.ofReal (PlatypusHermitianTesting.curve hA hB t) := by
  rw [threshold_lintegral]
  unfold PlatypusLayerCakeFinite.shifted PlatypusHermitianTesting.curve
  simp only [sub_zero]

theorem state_test_probability {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (htr : A.trace = 1)
    {P : Matrix ι ι ℂ} (hP : PlatypusSpectralEffects.Effect P) :
    PlatypusSpectralEffects.pairing A P ∈ Icc (0:ℝ) 1 := by
  let U : Matrix ι ι ℂ := hA.isHermitian.eigenvectorUnitary
  let e := hA.isHermitian.eigenvalues
  have hUU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hAe : A = PlatypusUnitaryTesting.expansion U e := by
    rw [PlatypusUnitaryTesting.expansion_eq_conjugate]
    simpa only [U, e, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hA.isHermitian.spectral_theorem
  have hte : ∑ k, e k = 1 := by
    have h := hA.isHermitian.trace_eq_sum_eigenvalues
    rw [htr] at h
    have hz : (∑ k, (e k : ℂ)) = (1:ℂ) := h.symm
    exact_mod_cast hz
  rw [hAe]
  exact PlatypusUnitaryTesting.pairing_probability_of_expansion U e
    (PlatypusUnitaryTesting.cols_normalized U (PlatypusUnitaryTesting.cols_of_adjoint_mul U hUU))
    hA.eigenvalues_nonneg hte P hP

theorem density_curve_secant {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ PlatypusHermitianTesting.curve hA.isHermitian hB y -
      PlatypusHermitianTesting.curve hA.isHermitian hB x ∧
    PlatypusHermitianTesting.curve hA.isHermitian hB y -
      PlatypusHermitianTesting.curve hA.isHermitian hB x ≤ y - x :=
  PlatypusTestingCurve.curve_secant (PlatypusHermitianTesting.curve_isGreatest hA.isHermitian hB)
    (fun q => state_test_probability hA htr q.prop) hxy

#print axioms threshold_lintegral
#print axioms hermitian_curve_lintegral
#print axioms state_test_probability
#print axioms density_curve_secant
end PlatypusSpectralMeasure
