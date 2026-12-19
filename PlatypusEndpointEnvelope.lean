module
public import PlatypusMarkedSite
@[expose] public section
namespace PlatypusEndpointEnvelope

theorem endpoint_log_envelope {a r φ : ℝ} (ha : 0 < a) (hr : 0 < r) (hφ : 0 < φ) :
    let v := Real.exp (-2 * a / r)
    let L := φ * (1 + v) ^ r
    0 ≤ Real.log (L / φ) ∧ Real.log (L / φ) ≤ r := by
  let v := Real.exp (-2 * a / r)
  have hv : 0 < v := Real.exp_pos _
  have hv' : v ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  have hbase : 0 < 1+v := by linarith
  have hl₀ : 0 ≤ Real.log (1+v) := Real.log_nonneg (by linarith)
  have hl₁ : Real.log (1+v) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos hbase
    linarith
  change 0 ≤ Real.log (φ * (1 + v) ^ r / φ) ∧ Real.log (φ * (1 + v) ^ r / φ) ≤ r
  rw [mul_comm φ, mul_div_cancel_right₀ _ hφ.ne', Real.log_rpow hbase]
  exact ⟨mul_nonneg hr.le hl₀, by simpa using mul_le_mul_of_nonneg_left hl₁ hr.le⟩
#print axioms endpoint_log_envelope
end PlatypusEndpointEnvelope
