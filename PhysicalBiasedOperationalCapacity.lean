module

public import PhysicalBiasedOperationalRates
public import PlatypusPhysicalTrimRate

@[expose] public section

namespace HeterogeneousPlatypus
open Filter
open scoped Topology

/-- The positive rate slack makes the achievable-rate set closed downwards
at its supremum. This is still ordinary asymptotic fidelity, not an
assertion of finite attainment at the capacity. -/
theorem nativePlatypusAchievable_at_limit {p C : ℝ}
    (h : ∀ r < C, NativePlatypusAchievable p r) :
    NativePlatypusAchievable p C := by
  rw [nativePlatypusAchievable_iff_double_slack]
  intro s hs e he
  have h' := (nativePlatypusAchievable_iff_double_slack.mp
    (h (C-s/2) (by linarith))) (s/2) (by linarith) e he
  filter_upwards [h'] with n hn
  exact nativeBlock_mono hn (by linarith) le_rfl

theorem nativePlatypus_achievable_iff_from_marked (hmark : NativeMarkedInteriorDirect)
    {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    NativePlatypusAchievable p r ↔ r ≤ Real.log (scalarCapacityValue (max p (1-p))) := by
  refine ⟨nativePlatypusAchievable_converse hp, ?_⟩
  intro hR
  exact nativePlatypusAchievable_mono
    (nativePlatypusAchievable_at_limit (fun _ hlt =>
      nativePlatypus_achievable_below_form_from_marked hmark hp hlt)) hR

#print axioms nativePlatypus_achievable_iff_from_marked
/-- Unassisted entanglement-transmission capacity of the specified
physical Platypus channel, in qubits per use. Includes arbitrary finite
complete Kraus encoders/decoders; no classical communication. -/
noncomputable def nativePlatypusOperationalBits (p : ℝ) : ℝ :=
  sSup {r | NativePlatypusAchievable p (r*Real.log 2)}

theorem nativePlatypusOperationalBits_eq_form_from_marked (hmark : NativeMarkedInteriorDirect)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    nativePlatypusOperationalBits p = Real.log (scalarCapacityValue (max p (1-p))) / Real.log 2 := by
  let U := Real.log (scalarCapacityValue (max p (1-p)))
  let C := U / Real.log 2
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg : IsGreatest {r | NativePlatypusAchievable p (r*Real.log 2)} C := by
    refine ⟨?_,?_⟩
    · change NativePlatypusAchievable p (C*Real.log 2)
      rw [nativePlatypus_achievable_iff_from_marked hmark hp]
      exact (div_mul_cancel₀ U hL.ne').le
    · intro r hr
      change NativePlatypusAchievable p (r*Real.log 2) at hr
      exact (le_div_iff₀ hL).mpr (nativePlatypusAchievable_converse hp hr)
  exact hg.csSup_eq

theorem nativePlatypusOperational_eq_regularized_from_marked (hmark : NativeMarkedInteriorDirect)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    nativePlatypusOperationalBits p = homogeneousBiasedRegularizedBits p := by
  rw [nativePlatypusOperationalBits_eq_form_from_marked hmark hp,
    homogeneous_biased_regularized_bits_closed p hp]
  by_cases hh : p < 1/2
  · simp only [hh,ite_true,max_eq_right (show p ≤ 1-p by linarith)]
  · simp only [hh,ite_false,max_eq_left (show 1-p ≤ p by linarith [le_of_not_gt hh])]

#print axioms nativePlatypusOperationalBits_eq_form_from_marked
#print axioms nativePlatypusOperational_eq_regularized_from_marked
end HeterogeneousPlatypus


namespace HeterogeneousPlatypus

theorem nativeMarkedInteriorDirect_proved : NativeMarkedInteriorDirect := by
  intro p t R δ hp ht hR hRC hδ
  exact PlatypusPhysicalTrimRate.eventually_physical_Z_rate p t R δ
    (by linarith [hp.1]) hp.2 ht.1 ht.2 hR hRC hδ.1 hδ.2

theorem all_parameter_platypus_operational_capacity
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    nativePlatypusOperationalBits p = Real.log (scalarCapacityValue (max p (1-p))) / Real.log 2 :=
  nativePlatypusOperationalBits_eq_form_from_marked nativeMarkedInteriorDirect_proved hp

theorem all_parameter_platypus_operational_regularization
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    nativePlatypusOperationalBits p = homogeneousBiasedRegularizedBits p :=
  nativePlatypusOperational_eq_regularized_from_marked nativeMarkedInteriorDirect_proved hp

theorem all_parameter_platypus_operational_rate_iff
    {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    NativePlatypusAchievable p r ↔ r ≤ Real.log (scalarCapacityValue (max p (1-p))) :=
  nativePlatypus_achievable_iff_from_marked nativeMarkedInteriorDirect_proved hp

#print axioms nativeMarkedInteriorDirect_proved
#print axioms all_parameter_platypus_operational_capacity
#print axioms all_parameter_platypus_operational_regularization
#print axioms all_parameter_platypus_operational_rate_iff
end HeterogeneousPlatypus
