module
public import PlatypusAffinityPowers

@[expose] public section
namespace PlatypusScalarAffinity
open MeasureTheory Set PlatypusAffinityPowers

noncomputable def kernel (P Q t : ℝ) : ℝ := min P (t*Q)*t^(-(3/2):ℝ)

theorem mul_high_eq_low {t : ℝ} (ht : 0 < t) :
    t*t^(-(3/2):ℝ) = t^(-(1/2):ℝ) := by
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  norm_num

theorem mul_half_inv_eq_half {t : ℝ} (ht : 0 < t) :
    t*t^(-(1/2):ℝ) = t^(1/2:ℝ) := by
  conv_lhs => lhs; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]
  norm_num

/-- The exact scalar kernel for classical affinity, including zero weights. -/
theorem scalar_affinity {P Q : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    IntegrableOn (kernel P Q) (Ioi 0) ∧
      (∫ t in Ioi 0, kernel P Q t) = 4*Real.sqrt (P*Q) := by
  by_cases hpz : P = 0
  · subst P
    have he : ∀ t ∈ Ioi (0:ℝ), kernel 0 Q t = 0 := by
      intro t ht
      rw [kernel,min_eq_left (mul_nonneg ht.le hq),zero_mul]
    exact ⟨(integrableOn_zero (s := Ioi (0:ℝ))).congr_fun (fun t ht => (he t ht).symm) measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi he).trans (by simp)⟩
  by_cases hqz : Q = 0
  · subst Q
    have he : kernel P 0 = fun _ => 0 := by funext t; simp [kernel,min_eq_right hp]
    simp [he]
  have hp' := lt_of_le_of_ne hp (Ne.symm hpz)
  have hq' := lt_of_le_of_ne hq (Ne.symm hqz)
  let c := P/Q
  have hc : 0 < c := div_pos hp' hq'
  have hcq : c*Q=P := div_mul_cancel₀ P hqz
  have hlo : ∀ t ∈ Ioc 0 c, kernel P Q t = Q*t^(-(1/2):ℝ) := by
    intro t ht
    have hle : t*Q ≤ P := hcq ▸ mul_le_mul_of_nonneg_right ht.2 hq
    rw [kernel,min_eq_right hle]
    calc
      _ = Q*(t*t^(-(3/2):ℝ)) := by ring
      _ = _ := by rw [mul_high_eq_low ht.1]
  have hhi : ∀ t ∈ Ioi c, kernel P Q t = P*t^(-(3/2):ℝ) := by
    intro t ht
    have hle : P ≤ t*Q := hcq ▸ mul_le_mul_of_nonneg_right ht.le hq
    rw [kernel,min_eq_left hle]
  have hil : IntegrableOn (kernel P Q) (Ioc 0 c) :=
    (IntegrableOn.congr_fun ((power_low hc).1.const_mul Q)) (fun t ht => (hlo t ht).symm) measurableSet_Ioc
  have hir : IntegrableOn (kernel P Q) (Ioi c) :=
    (IntegrableOn.congr_fun ((power_high hc).1.const_mul P)) (fun t ht => (hhi t ht).symm) measurableSet_Ioi
  have hi := hil.union hir
  rw [Ioc_union_Ioi_eq_Ioi hc.le] at hi
  refine ⟨hi,?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi hc.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hil hir,
      setIntegral_congr_fun measurableSet_Ioc hlo, setIntegral_congr_fun measurableSet_Ioi hhi,
      integral_const_mul, integral_const_mul, (power_low hc).2, (power_high hc).2]
  have hs : Real.sqrt (P*Q) = Q*c^(1/2:ℝ) := by
    rw [← hcq]
    calc
      Real.sqrt (c*Q*Q) = Real.sqrt c * Real.sqrt (Q*Q) := by
        rw [mul_assoc,Real.sqrt_mul hc.le]
      _ = Q*c^(1/2:ℝ) := by rw [Real.sqrt_mul_self hq,Real.sqrt_eq_rpow,mul_comm]
  rw [hs]
  calc
    _ = 2*(Q*c^(1/2:ℝ))+2*Q*(c*c^(-(1/2):ℝ)) := by rw [← hcq]; ring
    _ = _ := by rw [mul_half_inv_eq_half hc]; ring

#print axioms scalar_affinity
end PlatypusScalarAffinity
