module
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
namespace PlatypusScalarResolvent
open MeasureTheory Set Filter
open scoped Topology

noncomputable def primitive (a c s : ℝ) := Real.log (s + a) - Real.log (s + c)

theorem primitive_derivative {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) {s : ℝ}
    (hs : s ∈ Ici 0) :
    HasDerivAt (primitive a c) ((s+a)⁻¹ - (s+c)⁻¹) s := by
  have hsa : 0 < s + a := add_pos_of_nonneg_of_pos hs ha
  have hsc : 0 < s + c := add_pos_of_nonneg_of_pos hs (ha.trans_le hac)
  unfold primitive
  exact (((hasDerivAt_id s).add_const a).log hsa.ne').sub
    (((hasDerivAt_id s).add_const c).log hsc.ne') |>.congr_deriv (by simp [div_eq_mul_inv])

theorem primitive_limit {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    Tendsto (primitive a c) atTop (𝓝 0) := by
  have htop : Tendsto (fun s : ℝ => s + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hdiv : Tendsto (fun s : ℝ => (a-c)/(s+c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop htop
  have hlog := (Real.continuousAt_log (show (1:ℝ) ≠ 0 by norm_num)).tendsto.comp
    (show Tendsto (fun s : ℝ => 1+(a-c)/(s+c)) atTop (𝓝 1) from
      by simpa only [add_zero] using tendsto_const_nhds.add hdiv)
  simp only [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  have hsa : 0 < s + a := add_pos_of_nonneg_of_pos hs ha
  have hsc : 0 < s + c := add_pos_of_nonneg_of_pos hs (ha.trans_le hac)
  have he : 1 + (a-c)/(s+c) = (s+a)/(s+c) := by field_simp; ring
  change Real.log (1 + (a-c)/(s+c)) = primitive a c s
  rw [he, Real.log_div hsa.ne' hsc.ne']
  rfl

theorem integral_resolvent_difference {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    (∫ s in Ioi (0:ℝ), (s+a)⁻¹ - (s+c)⁻¹) = Real.log c - Real.log a := by
  have hd := fun s (hs : s ∈ Ici (0:ℝ)) => primitive_derivative ha hac hs
  have hp (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : 0 ≤ (s+a)⁻¹ - (s+c)⁻¹ :=
    sub_nonneg.mpr (inv_anti₀ (add_pos hs ha) (add_le_add_right hac s))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp (primitive_limit ha hac)]
  simp [primitive]

theorem integrable_resolvent_difference {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) :
    IntegrableOn (fun s : ℝ => (s+a)⁻¹ - (s+c)⁻¹) (Ioi (0:ℝ)) := by
  apply integrableOn_Ioi_deriv_of_nonneg'
    (fun s (hs : s ∈ Ici (0:ℝ)) => primitive_derivative ha hac hs) ?_ (primitive_limit ha hac)
  intro s hs
  exact sub_nonneg.mpr (inv_anti₀ (add_pos hs ha) (add_le_add_right hac s))

#print axioms integral_resolvent_difference
end PlatypusScalarResolvent
