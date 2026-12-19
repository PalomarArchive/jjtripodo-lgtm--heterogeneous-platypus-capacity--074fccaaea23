module
public import PlatypusTestingEntropyBound

@[expose] public section
namespace PlatypusGeneralHockey
open Set MeasureTheory Matrix
open PlatypusReverseProfile PlatypusSpectralEffects PlatypusMatrixLogWeights PlatypusInertiaResolvent
open PlatypusHockeyScaling PlatypusFrenkelDPI PlatypusMidpointProfile PlatypusFrenkelEntropy
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inverse_profile_general {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {u : ℝ} (hu : 0 < u) :
    profile hB hA u = u * profile hA hB u⁻¹ + B.trace.re-u*A.trace.re := by
  have hid (P : Matrix ι ι ℂ) :
      pairing (B-(u:ℂ) • A) P =
        u * pairing (A-((u⁻¹:ℝ):ℂ) • B) (1-P) + B.trace.re-u*A.trace.re := by
    rw [pairing_complement]
    simp only [pairing_sub, pairing_real_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul]
    field_simp [hu.ne']; ring
  have hl := positiveTrace_effectValues (hB.sub (smul_hermitian hA u))
  have hr := positiveTrace_effectValues (hA.sub (smul_hermitian hB u⁻¹))
  unfold profile
  rcases hl.1 with ⟨P,hP,hPE⟩
  rcases hr.1 with ⟨Q,hQ,hQE⟩
  apply le_antisymm
  · rw [hPE, hid]
    have h := mul_le_mul_of_nonneg_left (hr.2 ⟨1-P,effect_complement hP,rfl⟩) hu.le
    linarith
  · have h := hl.2 ⟨1-Q,effect_complement hQ,rfl⟩
    change pairing (B-(u:ℂ) • A) (1-Q) ≤ _ at h
    rw [hid, sub_sub_cancel, ← hQE] at h
    exact h


noncomputable def hockeyC {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ := profile hA hB t - (if t < 1 then A.trace.re-t*B.trace.re else 0)

theorem correction_change {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    correctedHockey hA hB t =
      hockeyC hA hB t/t+(Ioo (0:ℝ) 1).indicator (fun _ => A.trace.re-B.trace.re) t := by
  unfold correctedHockey hockeyC profile
  by_cases hh : t < 1
  · rw [ite_eq_left hh, max_eq_right (by linarith), indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from ⟨ht,hh⟩)]
    field_simp [ht.ne']; ring
  · rw [ite_eq_right hh,max_eq_left (by linarith), indicator_of_notMem (fun h => hh h.2)]
    simp

theorem hockeyC_integral {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    IntegrableOn (fun t => hockeyC hA.isHermitian hB.isHermitian t/t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), hockeyC hA.isHermitian hB.isHermitian t/t) =
      entropyDifference A B hA.isHermitian hB.isHermitian - A.trace.re+B.trace.re := by
  let j := (Ioo (0:ℝ) 1).indicator (fun _ => A.trace.re-B.trace.re)
  have hj : Integrable j := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp [Real.volume_Ioo])
  have hji : (∫ t in Ioi (0:ℝ), j t) = A.trace.re-B.trace.re := by
    unfold j
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0:ℝ) 1 ⊆ Ioi 0 from fun _ h => h.1)]
    simp
  obtain ⟨hI,hE⟩ := frenkel_corrected_supported hA hB hz
  have he : (fun t => correctedHockey hA.isHermitian hB.isHermitian t-j t) =ᵐ[
      volume.restrict (Ioi (0:ℝ))] (fun t => hockeyC hA.isHermitian hB.isHermitian t/t) :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by dsimp only; rw [correction_change _ _ ht]; dsimp [j]; ring)
  have hJ : IntegrableOn j (Ioi (0:ℝ)) := hj.integrableOn
  refine ⟨(hI.sub hJ).congr he,?_⟩
  rw [← integral_congr_ae he,integral_sub hI hJ,hE,hji]
  ring

theorem hockeyC_reverse {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    hockeyC hB hA t⁻¹ = t⁻¹*hockeyC hA hB t := by
  unfold hockeyC
  rw [inverse_profile_general hA hB (inv_pos.mpr ht), inv_inv]
  by_cases h : t < 1
  · have h' : ¬t⁻¹ < 1 := not_lt.mpr ((le_inv_comm₀ zero_lt_one ht).2 (by simpa using h.le))
    rw [ite_eq_right h', ite_eq_left h]
    field_simp [ht.ne']; ring
  · have h₁ : 1 < t := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn)
    have h' : t⁻¹ < 1 := (inv_lt_one₀ ht).2 h₁
    rw [ite_eq_left h', ite_eq_right h]
    ring

#print axioms hockeyC_integral
#print axioms hockeyC_reverse
end PlatypusGeneralHockey
