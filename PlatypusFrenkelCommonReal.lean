module
public import PlatypusFrenkelCommonLog

@[expose] public section
namespace PlatypusFrenkelCommonReal
open Matrix MeasureTheory Set PlatypusFrenkelCommonLog PlatypusFrenkelFibers PlatypusFrenkelMajorant
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent PlatypusMatrixLogWeights
open scoped ENNReal ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hockey_nonneg (A C : CMat ι) (hA : A.IsHermitian)
    (hC : C.IsHermitian) (t : ℝ) : 0 ≤ hockey A C hA hC t :=
  Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem hockeyENN_antitoneOn {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    AntitoneOn (fun t => ENNReal.ofReal (hockey A C hA.isHermitian hC t)) (Ioi 0) := by
  intro t ht u hu htu
  change ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA.isHermitian hC u).eigenvalues) ≤
    ENNReal.ofReal (PlatypusTestingCurve.posTrace (pencil_hermitian hA.isHermitian hC t).eigenvalues)
  rw [← sFiber_int hA.isHermitian hC u, ← sFiber_int hA.isHermitian hC t]
  apply lintegral_mono
  intro s
  by_cases hs : 0 < s
  · simp only [sFiber, hs, ite_true, shiftedCount, Nat.cast_le]
    exact shiftNat_t_antitone hA hC s ht hu htu
  · simp [sFiber, hs]

theorem hockey_cut_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    Measurable (fun t => if 0 < t then hockey A C hA.isHermitian hC t else 0) := by
  let g : ℝ → ℝ≥0∞ := fun t => if 0 < t then ENNReal.ofReal (hockey A C hA.isHermitian hC t) else ∞
  have hm : Measurable g := by
    apply Antitone.measurable
    intro t u htu
    by_cases ht : 0 < t
    · have hu := lt_of_lt_of_le ht htu
      simpa [g, ht, hu] using hockeyENN_antitoneOn hA hC ht hu htu
    · simp [g, ht]
  convert hm.ennreal_toReal using 1
  funext t
  by_cases ht : 0 < t
  · simp [g, ht, ENNReal.toReal_ofReal (hockey_nonneg A C hA.isHermitian hC t)]
  · simp [g, ht]

theorem hockey_majorant_le {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) (hc : ((c : ℂ) • 1 - C).PosSemidef) :
    hockey A ((c : ℂ) • 1) hA (smul_hermitian Matrix.isHermitian_one c) t ≤ hockey A C hA hC t := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have hh : (∫⁻ s, sFiber hA h1 t s) ≤ ∫⁻ s, sFiber hA hC t s := by
    apply lintegral_mono
    intro s
    by_cases hs : 0 < s
    · simpa [sFiber, hs] using count_majorant_mono hA hC c t s hc
    · simp [sFiber, hs]
  rw [sFiber_int, sFiber_int] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (hockey_nonneg A C hA hC t)).mp hh

noncomputable def commonReal (A C : CMat ι) (hA : A.IsHermitian) (hC : C.IsHermitian)
    (c t : ℝ) : ℝ :=
  if 0 < t then hockey A C hA hC t -
      hockey A ((c : ℂ) • 1) hA (smul_hermitian Matrix.isHermitian_one c) t else 0

theorem common_real_log {A C : CMat ι}
    (hA : A.PosSemidef) (hC : C.PosSemidef) (c : ℝ) (hc0 : 0 < c)
    (hc : ((c : ℂ) • 1 - C).PosSemidef)
    (hme : ∀ i, hC.isHermitian.eigenvalues i ≤ c)
    (hz : ∀ i, hC.isHermitian.eigenvalues i = 0 → spectralWeight A hC.isHermitian i = 0) :
    Integrable (commonReal A C hA.isHermitian hC.isHermitian c) ∧
    (∫ t : ℝ, commonReal A C hA.isHermitian hC.isHermitian c t) =
      (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re := by
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  let f := commonReal A C hA.isHermitian hC.isHermitian c
  let z := (A * spectralMatrix hC.isHermitian (fun x => Real.log c - Real.log x)).trace.re
  have hm : Measurable f := by
    convert (hockey_cut_measurable hA hC.isHermitian).sub (hockey_cut_measurable hA h1) using 1
    funext t
    by_cases ht : 0 < t <;> simp [f, commonReal, ht]
  have hn : ∀ t, 0 ≤ f t := by
    intro t
    by_cases ht : 0 < t
    · simpa [f, commonReal, ht] using sub_nonneg.mpr (hockey_majorant_le hA.isHermitian hC.isHermitian c t hc)
    · simp [f, commonReal, ht]
  have he : (∫⁻ t, ENNReal.ofReal (f t)) = ENNReal.ofReal z := by
    rw [← common_log_identity hA hC c hc0 hc hme hz]
    apply lintegral_congr
    intro t
    by_cases ht : 0 < t
    · simp only [f, commonReal, ht, ite_true]
      exact ENNReal.ofReal_sub _ (hockey_nonneg A ((c : ℂ) • 1) hA.isHermitian h1 t)
    · simp [f, commonReal, ht]
  have ha := ae_of_all (volume : Measure ℝ) hn
  have hi : Integrable f := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ha).mp
    rw [he]
    exact ENNReal.ofReal_ne_top
  have hz0 : 0 ≤ z := by
    unfold z
    rw [trace_spectralMatrix]
    apply Finset.sum_nonneg
    intro i _
    by_cases hh : hC.isHermitian.eigenvalues i = 0
    · simp [hz i hh]
    · have he := lt_of_le_of_ne (hC.eigenvalues_nonneg i) (Ne.symm hh)
      exact mul_nonneg (sub_nonneg.mpr (Real.log_le_log he (hme i))) (spectralWeight_nonneg hA hC.isHermitian i)
  refine ⟨hi, ?_⟩
  have hg := (ofReal_integral_eq_lintegral_ofReal hi ha).trans he
  exact ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn) hz0 |>.mp hg

#print axioms common_real_log
end PlatypusFrenkelCommonReal
