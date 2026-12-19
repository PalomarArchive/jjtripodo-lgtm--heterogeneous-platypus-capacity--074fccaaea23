module
public import PlatypusNormalizedMidpoint
public import PlatypusReverseProfile

@[expose] public section
namespace PlatypusSymmetricEntropyIntegral
open Set MeasureTheory Matrix Filter
open PlatypusMidpointProfile PlatypusFrenkelMidpoint PlatypusFrenkelEntropy
open PlatypusReverseProfile PlatypusNormalizedMidpoint PlatypusNormalizedEntropyLimit
open PlatypusMidpointCorrectionBound PlatypusMatrixDeficiency PlatypusScalarAffinity
open scoped ComplexOrder Topology

noncomputable def revCorrected (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - max (1-t) 0)/(1+t)^2

theorem inv_image : (fun t : ℝ => t⁻¹) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact inv_pos.mpr hs
  · intro ht
    exact ⟨t⁻¹, inv_pos.mpr ht, inv_inv _⟩

theorem inv_substitution (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), g t) = ∫ t in Ioi (0:ℝ), (1/t^2)*g t⁻¹ := by
  calc
    _ = ∫ t in (fun t : ℝ => t⁻¹) '' Ioi 0, g t := by rw [inv_image]
    _ = ∫ t in Ioi (0:ℝ), |-(t^2)⁻¹| • g t⁻¹ :=
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
        (fun t ht => (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt)
        (fun _ _ _ _ h => inv_injective h) g
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      change |-(t^2)⁻¹| • g t⁻¹ = (1/t^2)*g t⁻¹
      rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul, one_div]

theorem correction_inverse {t : ℝ} (ht : 0 < t) :
    max (1-t⁻¹) 0 = t⁻¹ * max (1-t) 0 + 1 - t⁻¹ := by
  have h : 0 < t⁻¹ := inv_pos.mpr ht
  by_cases h₁ : t ≤ 1
  · have h₂ : 1 ≤ t⁻¹ := (le_inv_comm₀ zero_lt_one ht).2 (by simpa using h₁)
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    field_simp [ht.ne']; ring
  · have h₂ : t⁻¹ ≤ 1 := (inv_le_one₀ ht).2 (le_of_not_ge h₁)
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem reverse_directed_entropy {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    entropyDifference B (midpoint A B) hB.isHermitian (midpoint_psd hA hB).isHermitian =
    ∫ t in Ioi (0:ℝ), revCorrected (profile hA.isHermitian hB.isHermitian) t := by
  have hm : midpoint B A = midpoint A B := by simp [PlatypusFrenkelMidpoint.midpoint, add_comm B A]
  have hd := directed_entropy hB hA hb
  have hEq : entropyDifference B (midpoint B A) hB.isHermitian (midpoint_psd hB hA).isHermitian =
      entropyDifference B (midpoint A B) hB.isHermitian (midpoint_psd hA hB).isHermitian := by
    congr 1
  rw [← hEq, hd, inv_substitution]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  unfold corrected revCorrected
  dsimp only
  rw [inverse_profile hA.isHermitian hB.isHermitian ha hb (inv_pos.mpr ht), inv_inv,
    correction_inverse ht]
  have hn : 1+t ≠ 0 := by positivity
  have hni : 1+t⁻¹ ≠ 0 := by positivity
  field_simp [ht.ne',hn,hni]; ring

theorem rev_weight_bound {t : ℝ} (ht : 0 < t) :
    1/(1+t)^2 ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show t*Real.sqrt t ≤ (1+t)^2 by
        rw [pow_two]
        exact mul_le_mul (show t ≤ 1+t by linarith) hs (Real.sqrt_nonneg t) (by positivity))
      (Real.rpow_nonneg ht.le _)

theorem two_weights_integrable {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ioi (0:ℝ))))
    (hd : ∀ {t}, 0 < t → 0 ≤ 1-f t ∧ 1-f t ≤ min t 1) :
    IntegrableOn (corrected f) (Ioi (0:ℝ)) ∧ IntegrableOn (revCorrected f) (Ioi (0:ℝ)) := by
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  constructor
  · have hmeas : AEStronglyMeasurable (corrected f) (volume.restrict (Ioi (0:ℝ))) := by
      unfold corrected
      exact (hf.sub (by fun_prop)).div₀ (by fun_prop)
    apply hm.mono' hmeas
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall (fun t ht => corrected_dominated ht (hd ht))
  · have hmeas : AEStronglyMeasurable (revCorrected f) (volume.restrict (Ioi (0:ℝ))) := by
      unfold revCorrected
      exact (hf.sub (by fun_prop)).div₀ (by fun_prop)
    apply hm.mono' hmeas
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    have h := correction_bounds (hd ht)
    rw [revCorrected, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
      div_eq_mul_inv, ← one_div, kernel, mul_one, min_comm]
    exact mul_le_mul h.2 (rev_weight_bound ht) (one_div_nonneg.mpr (by positivity))
      (le_min ht.le zero_le_one)

noncomputable def jsKernel (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t - max (1-t) 0)/(2*t*(1+t))

theorem jsKernel_eq {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    jsKernel f t = (corrected f t + revCorrected f t)/2 := by
  unfold jsKernel corrected revCorrected
  field_simp [ht.ne', show 1+t ≠ 0 by positivity]

theorem midpoint_js_entropy {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let hM := (midpoint_psd hA hB).isHermitian
    (entropyDifference A (midpoint A B) hA.isHermitian hM +
      entropyDifference B (midpoint A B) hB.isHermitian hM)/2 =
    ∫ t in Ioi (0:ℝ), jsKernel (profile hA.isHermitian hB.isHermitian) t := by
  dsimp only
  rw [directed_entropy hA hB ha, reverse_directed_entropy hA hB ha hb]
  obtain ⟨P,Q,_,_,_,_,hconv,_⟩ := PlatypusAffinityLimit.matrix_affinity_limit hA hB ha hb
  have hm : AEStronglyMeasurable (profile hA.isHermitian hB.isHermitian)
      (volume.restrict (Ioi (0:ℝ))) := by
    let n := fun m : ℕ => (m+1)*(m+1)
    let C := fun m => PlatypusAffinityLimit.classicalCurve
      (profile hA.isHermitian hB.isHermitian (PlatypusUniformGrid.knot m (n m))) (P m) (Q m) (n m+1)
    apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := C)
    · exact fun m => (classical_measurable _ (P m) (Q m) _).aestronglyMeasurable
    · exact (ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall (fun t ht => hconv t (show 0 < t from ht).le))
  obtain ⟨hf,hr⟩ := two_weights_integrable hm (fun ht => matrix_deficiency_bounds hA hB ha hb ht.le)
  rw [← integral_add hf hr, ← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (jsKernel_eq ht).symm)

#print axioms reverse_directed_entropy
#print axioms midpoint_js_entropy
end PlatypusSymmetricEntropyIntegral
