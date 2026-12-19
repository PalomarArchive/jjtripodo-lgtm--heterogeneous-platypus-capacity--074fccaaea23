module
public import PlatypusEntropyShape

@[expose] public section
namespace PlatypusOptimizerSpectrum

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2
noncomputable def v : ℝ := 1/Real.sqrt 5

theorem phi_pos : 0 < phi := by unfold phi; positivity
theorem v_pos : 0 < v := by unfold v; positivity

theorem spectra :
    (1-v)/2 = v/phi ∧ (1+v)/2 = phi*v ∧ phi*v+v/phi = 1 := by
  unfold phi v
  have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 5)^2 = 5 := Real.sq_sqrt (by norm_num)
  have hn : 1+Real.sqrt 5 ≠ 0 := by positivity
  constructor
  · field_simp [hs.ne', hn]
    nlinarith
  constructor
  · field_simp [hs.ne']; ring
  · field_simp [hs.ne', hn]
    nlinarith

noncomputable def xlogx (x : ℝ) := x*Real.log x

/-- Entropy difference of the exact receiver and environment spectra
at the one-use symmetric witness. Natural logarithms. -/
theorem optimizer_entropy_difference :
    -(2*xlogx ((1-v)/2)+xlogx v) +
      (xlogx ((1+v)/2)+xlogx ((1-v)/2)) = Real.log phi := by
  rw [spectra.1,spectra.2.1]
  unfold xlogx
  rw [Real.log_div v_pos.ne' phi_pos.ne',Real.log_mul phi_pos.ne' v_pos.ne']
  have hs := spectra.2.2
  calc
    _ = (phi*v+v/phi)*Real.log phi+(phi*v-v/phi-v)*Real.log v := by ring
    _ = _ := by
      have hv : phi*v-v/phi-v=0 := by linarith [spectra.1,spectra.2.1]
      rw [hs,hv,one_mul,zero_mul,add_zero]

#print axioms optimizer_entropy_difference
end PlatypusOptimizerSpectrum
