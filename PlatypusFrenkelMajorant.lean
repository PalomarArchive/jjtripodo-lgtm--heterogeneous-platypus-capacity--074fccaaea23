module
public import PlatypusInertiaResolvent
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section
namespace PlatypusFrenkelMajorant
open Matrix PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open PlatypusInertiaLayerCake PlatypusInertiaResolvent MeasureTheory
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_sub (A B : CMat ι) (x : ι → ℂ) : quad (A - B) x = quad A x - quad B x := by
  simp only [quad_dot, Matrix.sub_mulVec, dotProduct_sub]

omit [DecidableEq ι] in
theorem quad_nonneg_psd {A : CMat ι} (hA : A.PosSemidef) (x : ι → ℂ) :
    0 ≤ (quad A x).re := by
  rw [quad_dot]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1

noncomputable def shiftedCount {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℝ≥0∞ :=
  Nat.card (Pos (shifted_hermitian (pencil_hermitian hA hC t) s).eigenvalues)

theorem count_majorant_mono {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t s : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    shiftedCount hA (smul_hermitian Matrix.isHermitian_one c) t s ≤ shiftedCount hA hC t s := by
  unfold shiftedCount
  apply Nat.cast_le.mpr
  apply positive_card_mono
  intro x
  simp only [pencil, quad_sub, Complex.sub_re]
  have hh := quad_nonneg_psd hc x
  rw [quad_sub, Complex.sub_re] at hh
  linarith

noncomputable def majorantDifference {A C : CMat ι} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (c t s : ℝ) : ℝ≥0∞ :=
  if 0 < t ∧ 0 < s then shiftedCount hA hC t s -
    shiftedCount hA (smul_hermitian Matrix.isHermitian_one c) t s else 0

/-- This changes integration order for the pointwise nonnegative common-
majorant integrand, with joint measurability made an explicit premise. -/
theorem majorant_tonelli {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (c : ℝ)
    (hm : AEMeasurable (Function.uncurry (majorantDifference hA hC c))
      ((volume : Measure ℝ).prod volume)) :
    (∫⁻ t, ∫⁻ s, majorantDifference hA hC c t s) =
      ∫⁻ s, ∫⁻ t, majorantDifference hA hC c t s :=
  lintegral_lintegral_swap hm

#print axioms count_majorant_mono
#print axioms majorant_tonelli
end PlatypusFrenkelMajorant
