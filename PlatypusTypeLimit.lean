module

public import PlatBiasedEndpoint
public import PlatypusTypeCount

@[expose] public section

open Filter
open scoped Topology
namespace PlatypusTypeLimit

/-- The macroscopic log-support formula after observing mark fraction a in a
type having zero fraction r. -/
noncomputable def supportRate (r a : ℝ) : ℝ :=
  (1-a)*Real.binEntropy ((r-a)/(1-a))

theorem supportRate_continuousAt (r a : ℝ) (ha : a ≠ 1) :
    ContinuousAt (fun v : ℝ × ℝ => supportRate v.1 v.2) (r,a) := by
  unfold supportRate
  have h1 : ContinuousAt (fun v : ℝ × ℝ => (1:ℝ)-v.2) (r,a) :=
    continuousAt_const.sub continuousAt_snd
  have h2 : ContinuousAt (fun v : ℝ × ℝ => v.1-v.2) (r,a) :=
    continuousAt_fst.sub continuousAt_snd
  exact h1.mul (Real.binEntropy_continuous.continuousAt.comp (h2.div h1 (sub_ne_zero.mpr ha.symm)))

theorem supportRate_at_channel (p r : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    supportRate r (r*(1-p)) = HeterogeneousPlatypus.coherentScalar p (1-r) := by
  rw [HeterogeneousPlatypus.coherentScalar_conditional hp0 hp1 (by linarith) (by linarith)]
  unfold supportRate
  let x := 1-r*(1-p)
  have hx : 0 < x := by
    dsimp [x]
    nlinarith only [mul_pos hr0 hp0, hr1]
  have h1 : p+(1-p)*(1-r) = x := by dsimp [x]; ring
  have h2 : 1-(1-r)/x = (r-r*(1-p))/x := by
    field_simp [hx.ne']
    dsimp [x]
    ring
  rw [h1, ← h2, Real.binEntropy_one_sub]

/-- No asymptotic equipartition theorem: convergence of the two frequency
ratios, followed by elementary binary-entropy continuity, suffices. -/
theorem supportRate_tendsto {T : Type*} {l : Filter T} {r a : T → ℝ}
    {r₀ p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1)
    (hR : Tendsto r l (𝓝 r₀)) (hA : Tendsto a l (𝓝 (r₀*(1-p)))) :
    Tendsto (fun i => supportRate (r i) (a i)) l
      (𝓝 (HeterogeneousPlatypus.coherentScalar p (1-r₀))) := by
  have hm : r₀*(1-p) ≠ 1 := by nlinarith only [mul_pos hr0 hp0, hr1]
  have H := (supportRate_continuousAt r₀ (r₀*(1-p)) hm).tendsto.comp
    (hR.prodMk_nhds hA)
  rw [supportRate_at_channel p r₀ hp0 hp1 hr0 hr1] at H
  exact H

#print axioms supportRate_at_channel
#print axioms supportRate_tendsto
end PlatypusTypeLimit
