module
public import PlatypusNormalizedEntropyLimit
public import PlatypusMidpointTail
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
namespace PlatypusNormalizedMidpoint
open Set MeasureTheory Matrix
open PlatypusMidpointProfile PlatypusMidpointTail PlatypusFrenkelMidpoint
open PlatypusFrenkelEntropy PlatypusHockeyScaling PlatypusNormalizedEntropyLimit
open scoped ComplexOrder

noncomputable def subst (u : ℝ) : ℝ := 2*u/(1+u)

theorem subst_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt subst (2/(1+u)^2) u := by
  unfold subst
  have h := ((hasDerivAt_const u (2:ℝ)).mul (hasDerivAt_id u)).div
    ((hasDerivAt_const u (1:ℝ)).add (hasDerivAt_id u)) (show 1+u ≠ 0 by positivity)
  change HasDerivAt (fun u : ℝ => 2*u/(1+u))
    (((0*u+2*1)*(1+u)-2*u*(0+1))/(1+u)^2) u at h
  convert h using 1; ring

theorem subst_image : subst '' Ioi (0:ℝ) = Ioo 0 2 := by
  ext t
  constructor
  · rintro ⟨u,hu,rfl⟩
    change 0 < u at hu
    exact ⟨by unfold subst; positivity, (div_lt_iff₀ (by positivity)).2 (by linarith)⟩
  · intro ht
    have hp : 0 < 2-t := sub_pos.mpr ht.2
    refine ⟨t/(2-t), div_pos ht.1 hp, ?_⟩
    unfold subst
    field_simp [hp.ne']; ring

theorem subst_inj : InjOn subst (Ioi (0:ℝ)) := by
  intro u hu v hv h
  change 0 < u at hu
  change 0 < v at hv
  have eq := (div_eq_div_iff (show 1+u ≠ 0 by positivity)
    (show 1+v ≠ 0 by positivity)).1 h
  nlinarith

theorem weight_identity (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    2/(1+u)^2 * ((1-subst u/2)*f (subst u/(2-subst u))-max 0 (1-subst u)) /
      subst u = corrected f u := by
  have hd : 0 < 1+u := by positivity
  have h₂ : 0 < 2-subst u := sub_pos.mpr ((div_lt_iff₀ hd).2 (by linarith))
  have harg : subst u/(2-subst u) = u := by unfold subst; field_simp [hd.ne', h₂.ne']; ring
  have ha : 1-subst u/2 = 1/(1+u) := by unfold subst; field_simp [hd.ne']; ring
  have hb : 1-subst u = (1/(1+u))*(1-u) := by unfold subst; field_simp [hd.ne']; ring
  have hm : max 0 ((1/(1+u))*(1-u)) = (1/(1+u))*max 0 (1-u) := by
    simpa only [mul_zero] using (mul_max_of_nonneg (0:ℝ) (1-u) (show 0 ≤ 1/(1+u) by positivity)).symm
  rw [harg, ha, hb, hm]
  unfold corrected subst
  rw [max_comm 0 (1-u)]
  field_simp [hd.ne',hu.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem directed_entropy {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) :
    entropyDifference A (midpoint A B) hA.isHermitian (midpoint_psd hA hB).isHermitian =
    ∫ u in Ioi (0:ℝ), corrected (profile hA.isHermitian hB.isHermitian) u := by
  let hM := midpoint_psd hA hB
  let g := correctedHockey hA.isHermitian hM.isHermitian
  have hF := frenkel_corrected_supported hA hM
    (fun i hi => (midpoint_kernel_weights hA hB i hi).1)
  change IntegrableOn g (Ioi 0) ∧ (∫ t in Ioi 0, g t) = _ at hF
  rw [← hF.2]
  have hz : ∀ t ∈ Ioi (0:ℝ) \ Ioo 0 2, g t = 0 := by
    intro t ht
    have hlt : 0 < t := ht.1
    have hge : 2 ≤ t := le_of_not_gt (fun h => ht.2 ⟨hlt,h⟩)
    simpa only [g, correctedHockey, corrected_integrand hA hM.isHermitian hlt] using
      (midpoint_corrected_integrand_tail hA hB hge)
  have hcut : (∫ t in Ioi (0:ℝ), g t) = ∫ t in Ioo (0:ℝ) 2, g t := by
    have hsub : Ioo (0:ℝ) 2 ⊆ Ioi 0 := fun _ h => h.1
    rw [← integral_add_compl measurableSet_Ioo (μ := volume.restrict (Ioi 0)) hF.1,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub,
      Measure.restrict_restrict measurableSet_Ioo.compl]
    rw [show (Ioo (0:ℝ) 2)ᶜ ∩ Ioi 0 = Ioi 0 \ Ioo 0 2 from inter_comm _ _,
      setIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioo) hz]
    simp
  rw [hcut, ← subst_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u hu => (subst_deriv hu).hasDerivWithinAt) subst_inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  change 0 < u at hu
  have hp : 0 < subst u := by unfold subst; positivity
  have ht : subst u < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have htr : A.trace.re = 1 := by rw [ha]; norm_num
  change |2/(1+u)^2| • g (subst u) = _
  rw [abs_of_nonneg (by positivity), smul_eq_mul]
  unfold g correctedHockey
  change 2/(1+u)^2 * ((profile hA.isHermitian hM.isHermitian (subst u) -
    max 0 (1-subst u)*A.trace.re)/subst u) = _
  rw [midpoint_profile hA hB ht, htr, mul_one, mul_div_assoc']
  exact weight_identity _ hu

#print axioms directed_entropy
end PlatypusNormalizedMidpoint
