module
public import PlatypusHockeyTriangle

@[expose] public section
namespace PlatypusOverlapBridge
open Set Filter MeasureTheory Matrix
open PlatypusAffinityLimit PlatypusAffinityDeficiency PlatypusUniformGrid
open PlatypusMidpointProfile PlatypusNormalizedEntropyLimit PlatypusScalarAffinity
open PlatypusGeneralHockey PlatypusHockeyTriangle PlatypusMatrixDeficiency
open PlatypusFrenkelEntropy PlatypusMatrixLogWeights
open scoped Topology ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem square_image : (fun s : ℝ => s^2) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    change 0 < s at hs
    exact pow_pos hs _
  · intro ht
    change 0 < t at ht
    exact ⟨Real.sqrt t,Real.sqrt_pos.2 ht,Real.sq_sqrt ht.le⟩

theorem square_jacobian (g : ℝ → ℝ) :
    IntegrableOn g (Ioi (0:ℝ)) ↔ IntegrableOn (fun s => 2*s*g (s^2)) (Ioi (0:ℝ)) := by
  have hder (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*s) (Ioi (0:ℝ)) s := by
    have h := ((hasDerivAt_id s).pow 2).hasDerivWithinAt (s := Ioi (0:ℝ))
    change HasDerivWithinAt (fun x : ℝ => x^2) ((2:ℝ)*s^1*1) (Ioi (0:ℝ)) s at h
    simpa only [pow_one,mul_one] using h
  have hinj : InjOn (fun s : ℝ => s^2) (Ioi 0) := by
    intro a ha b hb h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by
      have ha' : 0 < a := ha
      have hb' : 0 < b := hb
      linarith)
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj g
  rw [square_image] at h
  have he : (fun s : ℝ => |2*s| • g (s^2)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun s => 2*s*g (s^2)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Eventually.of_forall (fun s hs => by
      have hs' : 0 < s := hs
      dsimp only
      rw [abs_of_nonneg (by positivity),smul_eq_mul])
  exact h.trans (integrable_congr he)

theorem square_substitution (g : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), g t) = ∫ s in Ioi (0:ℝ), 2*s*g (s^2) := by
  have hder (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun x : ℝ => x^2) (2*s) (Ioi (0:ℝ)) s := by
    have h := ((hasDerivAt_id s).pow 2).hasDerivWithinAt (s := Ioi (0:ℝ))
    change HasDerivWithinAt (fun x : ℝ => x^2) ((2:ℝ)*s^1*1) (Ioi (0:ℝ)) s at h
    simpa only [pow_one,mul_one] using h
  have hinj : InjOn (fun s : ℝ => s^2) (Ioi 0) := by
    intro a ha b hb h
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_right (by
      have ha' : 0 < a := ha
      have hb' : 0 < b := hb
      linarith)
  conv_lhs => rw [← square_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s := hs
  dsimp only
  rw [abs_of_nonneg (by positivity),smul_eq_mul]

theorem aesm_profile {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    AEStronglyMeasurable (profile hA.isHermitian hB.isHermitian) (volume.restrict (Ioi (0:ℝ))) := by
  obtain ⟨P,Q,_,_,_,_,hconv,_⟩ := matrix_affinity_limit hA hB ha hb
  let n := fun m : ℕ => (m+1)*(m+1)
  let C := fun m => classicalCurve
    (profile hA.isHermitian hB.isHermitian (knot m (n m))) (P m) (Q m) (n m+1)
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := C)
  · exact fun m => (classical_measurable _ (P m) (Q m) _).aestronglyMeasurable
  · exact (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall (fun t ht => hconv t (show 0 < t from ht).le))

theorem testing_defect_identity {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let g := fun t => hockeyC hA.isHermitian hB.isHermitian t*t^(-(3/2):ℝ)
    IntegrableOn g (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), g t) = 4 - ∫ t in Ioi (0:ℝ), densityKernel f t := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  have hF := aesm_profile hA hB ha hb
  have hMeas : AEStronglyMeasurable (densityKernel f) (volume.restrict (Ioi (0:ℝ))) := by
    unfold densityKernel
    exact ((aestronglyMeasurable_const.sub hF).mul (by fun_prop))
  have hK := scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one
  have hI := hK.1.mono' hMeas ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall (fun t ht => by
      have ht' : 0 < t := ht
      have h := matrix_deficiency_bounds hA hB ha hb ht'.le
      change 0 ≤ 1-f t ∧ 1-f t ≤ min t 1 at h
      simp only [densityKernel,kernel,mul_one,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg h.1 (Real.rpow_nonneg ht'.le _)),min_comm 1 t]
      exact mul_le_mul_of_nonneg_right h.2 (Real.rpow_nonneg ht'.le _))))
  have hEq : (fun t => kernel 1 1 t - densityKernel f t) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun t => hockeyC hA.isHermitian hB.isHermitian t*t^(-(3/2):ℝ)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun t ht => ?_)
    have ht' : 0 < t := ht
    have ha' : A.trace.re = 1 := by rw [ha]; norm_num
    have hb' : B.trace.re = 1 := by rw [hb]; norm_num
    dsimp [kernel,densityKernel,hockeyC,f]
    rw [mul_one,ha',hb',mul_one]
    by_cases hh : t < 1
    · rw [ite_eq_left hh,min_eq_right hh.le]
      ring
    · rw [ite_eq_right hh,min_eq_left (le_of_not_gt hh)]
      ring
  refine ⟨(hK.1.sub hI).congr hEq,?_⟩
  rw [← integral_congr_ae hEq, integral_sub hK.1 hI,hK.2]
  norm_num [f]

#print axioms square_jacobian
#print axioms testing_defect_identity
end PlatypusOverlapBridge
