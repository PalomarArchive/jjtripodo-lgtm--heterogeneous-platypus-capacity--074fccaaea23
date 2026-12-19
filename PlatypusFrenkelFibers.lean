module
public import PlatypusFrenkelMeasurable

@[expose] public section
namespace PlatypusFrenkelFibers
open Set MeasureTheory Matrix PlatypusInertiaResolvent PlatypusFrenkelMajorant PlatypusFrenkelMeasurable
open PlatypusInertiaLayerCake
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sFiber {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℝ≥0∞ :=
  if 0 < s then shiftedCount hA hC t s else 0

theorem sFiber_measurable {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t : ℝ) : Measurable (sFiber hA hC t) := by
  have hm : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  exact Measurable.ite measurableSet_Ioi
    (hm.comp (shiftNat_s_antitone hA hC t).measurable) measurable_const

theorem sFiber_int {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t : ℝ) :
    (∫⁻ s, sFiber hA hC t s) =
      ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues) :=
  shifted_inertia_lintegral (pencil_hermitian hA hC t)

theorem majorant_inner_s {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) (ht : 0 < t) :
    (∫⁻ s, majorantDifference hA hC c t s) =
      ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA hC t).eigenvalues) -
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA (smul_hermitian Matrix.isHermitian_one c) t).eigenvalues) := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have heq (s : ℝ) : majorantDifference hA hC c t s = sFiber hA hC t s - sFiber hA h1 t s := by
    by_cases hs : 0 < s
    · simp [majorantDifference, sFiber, ht, hs]
    · simp [majorantDifference, sFiber, ht, hs]
  simp_rw [heq]
  rw [lintegral_sub (sFiber_measurable hA h1 t)]
  · rw [sFiber_int, sFiber_int]
  · rw [sFiber_int]; exact ENNReal.ofReal_ne_top
  · apply ae_of_all
    intro s
    by_cases hs : 0 < s
    · simpa [sFiber, hs] using count_majorant_mono hA hC c t s hc
    · simp [sFiber, hs]

noncomputable def tFiber {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (s t : ℝ) : ℝ≥0∞ :=
  if 0 < t then shiftedCount hA hC t s else 0

theorem tFiber_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) : Measurable (tFiber hA.isHermitian hC s) := by
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  have heq : tFiber hA.isHermitian hC s = fun t => if 0 < t then
      (extendT hA.isHermitian hC t s : ℝ≥0∞) else 0 := by
    funext t
    by_cases ht : 0 < t <;> simp [tFiber, shiftedCount, extendT, shiftNat, ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (hcast.comp (extendT_section_measurable hA hC s)) measurable_const

theorem shifted_cylinder {A C : CMat ι} (hA : A.IsHermitian)
    (hC : C.IsHermitian) (s t : ℝ) :
    tFiber hA hC s t =
      if 0 < t then (Nat.card (PlatypusInertiaDiagonal.Pos
        (pencil_hermitian hA (hC.add (smul_hermitian Matrix.isHermitian_one s)) t).eigenvalues)
          : ℝ≥0∞) else 0 := by
  unfold tFiber shiftedCount
  by_cases ht : 0 < t
  · simp only [ht, ite_true]
    have he : pencil A C t - (s : ℂ) • 1 = pencil A (C + (s : ℂ) • 1) t := by
      unfold pencil
      exact sub_sub _ _ _
    exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) (PlatypusInertiaHermitian.inertia_positive_card (shifted_hermitian (pencil_hermitian hA hC t) s)
      (pencil_hermitian hA (hC.add (smul_hermitian Matrix.isHermitian_one s)) t)
      1 1 (by simp) (by simp) (by simpa using he))
  · simp [ht]

theorem tFiber_int {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) (hCs : (C + (s : ℂ) • 1).PosDef) :
    (∫⁻ t, tFiber hA.isHermitian hC s t) =
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) := by
  simp_rw [shifted_cylinder]
  exact inertia_resolvent hA hCs

theorem majorant_inner_t {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (c s : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) (hs : 0 < s)
    (hCs : (C + (s : ℂ) • 1).PosDef) (hcs : ((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι)).PosDef) :
    (∫⁻ t, majorantDifference hA.isHermitian hC c t s) =
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) -
      ENNReal.ofReal ((A * (((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι))⁻¹)).trace.re) := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have heq (t : ℝ) : majorantDifference hA.isHermitian hC c t s =
      tFiber hA.isHermitian hC s t - tFiber hA.isHermitian h1 s t := by
    by_cases ht : 0 < t
    · simp [majorantDifference, tFiber, ht, hs]
    · simp [majorantDifference, tFiber, ht]
  simp_rw [heq]
  rw [lintegral_sub (tFiber_measurable hA h1 s)]
  · rw [tFiber_int hA hC s hCs, tFiber_int hA h1 s hcs]
  · rw [tFiber_int hA h1 s hcs]; exact ENNReal.ofReal_ne_top
  · apply ae_of_all
    intro t
    by_cases ht : 0 < t
    · simpa [tFiber, ht] using count_majorant_mono hA.isHermitian hC c t s hc
    · simp [tFiber, ht]

omit [Fintype ι] in
theorem posDef_scalar_identity {s : ℝ} (hs : 0 < s) :
    ((s : ℂ) • (1 : CMat ι)).PosDef := by
  have he : ((s : ℂ) • (1 : CMat ι)) = Matrix.diagonal (fun _ => (s : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp
    · simp [hij]
  rw [he]
  exact Matrix.PosDef.diagonal (fun _ => (Complex.zero_lt_real.mpr hs))

/-- Girardi's equality of the two integrated nonnegative differences.
No measurability or integrability hypotheses are left for the inputs.
The identification with the trace logarithm is a separate analytic step. -/
theorem main_nonnegative_identity {A C : CMat ι}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    (∫⁻ t : ℝ, if 0 < t then
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA.isHermitian hC.isHermitian t).eigenvalues) -
      ENNReal.ofReal (PlatypusTestingCurve.posTrace
        (pencil_hermitian hA.isHermitian (smul_hermitian Matrix.isHermitian_one c) t).eigenvalues)
      else 0) =
    (∫⁻ s : ℝ, if 0 < s then
      ENNReal.ofReal ((A * (C + (s : ℂ) • 1)⁻¹).trace.re) -
      ENNReal.ofReal ((A * (((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι))⁻¹)).trace.re)
      else 0) := by
  trans (∫⁻ t, ∫⁻ s, majorantDifference hA.isHermitian hC.isHermitian c t s)
  · apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simpa [ht] using (majorant_inner_s hA.isHermitian hC.isHermitian c t hc ht).symm
    · simp [majorantDifference, ht]
  rw [majorant_tonelli_exact hA hC.isHermitian c]
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · have hcs : ((c : ℂ) • 1 + (s : ℂ) • (1 : CMat ι)).PosDef := by
      rw [← add_smul, ← Complex.ofReal_add]
      exact posDef_scalar_identity (add_pos_of_nonneg_of_pos hc0 hs)
    simpa [hs] using majorant_inner_t hA hC.isHermitian c s hc hs
      (Matrix.PosDef.posSemidef_add hC (posDef_scalar_identity hs)) hcs
  · simp [majorantDifference, hs]

#print axioms main_nonnegative_identity
#print axioms majorant_inner_t
#print axioms majorant_inner_s
#print axioms tFiber_int
end PlatypusFrenkelFibers
