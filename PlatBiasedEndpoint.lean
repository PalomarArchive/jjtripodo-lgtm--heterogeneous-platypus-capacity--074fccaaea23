module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PlatBiasedCandidate

@[expose] public section

namespace HeterogeneousPlatypus
open Filter Set
open scoped Topology

noncomputable def biasedObjective (p x : ℝ) : ℝ :=
  x+Real.exp (Real.binEntropy p)*beadPower p 1 x

noncomputable def scalarCapacityValue (p : ℝ) : ℝ :=
  sSup ((biasedObjective p) '' Icc (1/2) 1)

theorem scalarCapacityValue_attained_interior {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1) :
    ∃ x ∈ Ioo p 1, scalarCapacityValue p = biasedObjective p x ∧
      Real.exp (Real.binEntropy p)*beadPower p 1 x = x*(1-x)/(x-p) := by
  obtain ⟨a,_,hpa,hda⟩ := prescribed_clock_weight hp hp1 (Real.exp_pos (Real.binEntropy p))
  let x := scalarClockX a 0
  have hx1 : x < 1 := (scalarClockX_pos_lt_one a 0).2
  have hGreat : IsGreatest ((biasedObjective p) '' Icc (1/2) 1) (biasedObjective p x) := by
    refine ⟨⟨x,⟨hp.trans hpa.le,hx1.le⟩,rfl⟩,?_⟩
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hy
    unfold biasedObjective
    rw [← hda]
    exact calibrated_clock_maximizes hp hpa (by linarith [hu.1]) hu.2
  have h := (biasedClock_endpoint_normalization hpa).2.1
  change endpointW p a*beadPower p 1 x = _ at h
  rw [hda] at h
  exact ⟨x,⟨hpa,hx1⟩,hGreat.csSup_eq,h⟩

theorem scalarCapacityValue_at_one : scalarCapacityValue 1 = 2 := by
  have hEval : ∀ x : ℝ, biasedObjective 1 x = x+x := by
    intro x
    simp [biasedObjective, beadPower, Real.rpow_zero, Real.rpow_one]
  have hg : IsGreatest ((biasedObjective (1:ℝ)) '' Icc (1/2) 1) 2 := by
    refine ⟨⟨1,⟨by norm_num, le_rfl⟩, by rw [hEval]; norm_num⟩,?_⟩
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [hEval]
    linarith [hu.2]
  exact hg.csSup_eq

theorem biased_bead_at_own_bias_max {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    beadPower p 1 x ≤ beadPower p 1 p := by
  have h := beadRatio_tangent hp0.le hp1.le hp0 hp1 hx0 hx1
  have he : p*(x/p)+(1-p)*((1-x)/(1-p)) = 1 := by
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    ring
  rwa [he, mul_one] at h

/-- A direct sharp-order endpoint squeeze. It is stronger than the
manuscript's continuity argument and uses no optimizer limit. -/
theorem scalarCapacityValue_squeeze {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p ≤ 1) :
    1+p ≤ scalarCapacityValue p ∧ scalarCapacityValue p ≤ 2 := by
  rcases eq_or_lt_of_le hp1 with rfl | hp1
  · rw [scalarCapacityValue_at_one]
    norm_num
  obtain ⟨x,hx,hC,_⟩ := scalarCapacityValue_attained_interior hp hp1
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := hp0.trans hx.1
  have hEt : Real.exp (Real.binEntropy p)*beadPower p 1 p = 1 := by
    rw [bead_eq_exp_neg_entropy hp0 hp1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hU : scalarCapacityValue p ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left (biased_bead_at_own_bias_max hp0 hp1 hx0.le hx.2.le)
      (Real.exp_pos (Real.binEntropy p)).le
    rw [hEt] at h
    rw [hC,biasedObjective]
    linarith only [h,hx.2.le]
  obtain ⟨a,_,hpa,hda⟩ := prescribed_clock_weight hp hp1 (Real.exp_pos (Real.binEntropy p))
  let z := scalarClockX a 0
  have hz : z ∈ Icc (1/2) 1 := ⟨hp.trans hpa.le,(scalarClockX_pos_lt_one a 0).2.le⟩
  have hg : IsGreatest (biasedObjective p '' Icc (1/2) 1) (biasedObjective p z) := by
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    intro y hy
    obtain ⟨u,hu,rfl⟩ := hy
    unfold biasedObjective
    rw [← hda]
    exact calibrated_clock_maximizes hp hpa (by linarith [hu.1]) hu.2
  have hl : biasedObjective p p ≤ scalarCapacityValue p := by
    rw [scalarCapacityValue,hg.csSup_eq]
    exact hg.2 ⟨p,⟨hp,hp1.le⟩,rfl⟩
  unfold biasedObjective at hl
  rw [hEt] at hl
  exact ⟨by linarith only [hl],hU⟩

theorem scalarCapacityValue_tendsto_one :
    Tendsto scalarCapacityValue (𝓝[<] (1:ℝ)) (𝓝 2) := by
  have hL : Tendsto (fun p : ℝ => 1+p) (𝓝[<] 1) (𝓝 2) := by
    have hh : ContinuousAt (fun p : ℝ => 1+p) 1 := by fun_prop
    have h := hh.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    norm_num at h
    exact h
  have hI : ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Icc (1/2:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with p hp1 hp
    exact ⟨hp.le,hp1.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    (hI.mono (fun _ h => (scalarCapacityValue_squeeze h.1 h.2).1))
    (hI.mono (fun _ h => (scalarCapacityValue_squeeze h.1 h.2).2))

theorem scalarOptimizer_x_tendsto_one {x : ℝ → ℝ}
    (hx : ∀ᶠ p in 𝓝[<] (1:ℝ), x p ∈ Icc p 1) :
    Tendsto x (𝓝[<] 1) (𝓝 1) := by
  have h : Tendsto (fun p : ℝ => p) (𝓝[<] (1:ℝ)) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hx.mono (fun _ h => h.1)) (hx.mono (fun _ h => h.2))

#print axioms scalarCapacityValue_at_one
#print axioms scalarCapacityValue_squeeze
#print axioms scalarCapacityValue_tendsto_one
#print axioms scalarOptimizer_x_tendsto_one

theorem coherentScalar_conditional {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hm0 : 0 < m) (hm1 : m < 1) :
    let x := p+(1-p)*m
    coherentScalar p m = x*Real.binEntropy (m/x) := by
  dsimp only
  let x := p+(1-p)*m
  let v := (1-m)*p
  let w := (1-m)*(1-p)
  have hvm : v+m=x := by unfold v x; ring
  have hwx : w=1-x := by unfold w x; ring
  have h1m := sub_pos.mpr hm1
  have hv : 0 < v := mul_pos h1m hp0
  have hx0 : 0 < x := hvm ▸ add_pos hv hm0
  have h₁ : 1-m/x=v/x := by field_simp [hx0.ne']; linarith only [hvm]
  have hR : probabilityEntropy (localReceiverMass p m) =
      -(v*Real.log v+w*Real.log w+m*Real.log m) := by
    simp [probabilityEntropy,localReceiverMass,Fin.sum_univ_succ,v,w,add_assoc]
  have hE : probabilityEntropy (localEnvironmentMass p m) =
      -(x*Real.log x+w*Real.log w) := by
    simp [probabilityEntropy,localEnvironmentMass,Fin.sum_univ_two,x,w,mul_comm]
  rw [← local_mass_entropy hp0 hp1 hm0 hm1, hR,hE]
  change _ = x*Real.binEntropy (m/x)
  rw [Real.binEntropy,Real.log_inv,Real.log_inv,h₁,Real.log_div hm0.ne' hx0.ne',
    Real.log_div hv.ne' hx0.ne']
  field_simp [hx0.ne']
  linear_combination (x*Real.log x)*hvm

theorem binEntropy_tendsto_maximizer {α : Type*} {l : Filter α} {f : α → ℝ}
    (hdom : ∀ᶠ i in l, f i ∈ Icc (0:ℝ) 1)
    (hmax : Tendsto (fun i => Real.binEntropy (f i)) l (𝓝 (Real.log 2))) :
    Tendsto f l (𝓝 (1/2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := min ε (1/4)
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have heQ : e ≤ 1/4 := min_le_right _ _
  have hL : Real.binEntropy ((1:ℝ)/2-e) < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by simp [one_div]; linarith)
  have hR : Real.binEntropy ((1:ℝ)/2+e) < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by simp [one_div]; linarith)
  have ht := hmax.eventually (eventually_gt_nhds (max_lt hL hR))
  filter_upwards [hdom,ht] with i hi hhi
  have hlow : (1:ℝ)/2-e < f i := by
    by_contra! h
    have ho := Real.binEntropy_strictMonoOn.monotoneOn
      (show f i ∈ Icc (0:ℝ) 2⁻¹ from ⟨hi.1,by rw [← one_div]; linarith⟩)
      (show (1:ℝ)/2-e ∈ Icc (0:ℝ) 2⁻¹ from ⟨by linarith,by rw [← one_div]; linarith⟩) h
    exact not_lt_of_ge (ho.trans (le_max_left _ _)) hhi
  have hhigh : f i < (1:ℝ)/2+e := by
    by_contra! h
    have ho := Real.binEntropy_strictAntiOn.antitoneOn
      (show (1:ℝ)/2+e ∈ Icc 2⁻¹ 1 from ⟨by rw [← one_div]; linarith,by linarith⟩)
      (show f i ∈ Icc 2⁻¹ 1 from ⟨by rw [← one_div]; linarith,hi.2⟩) h
    exact not_lt_of_ge (ho.trans (le_max_right _ _)) hhi
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

#print axioms coherentScalar_conditional
#print axioms binEntropy_tendsto_maximizer

/-- Any certified stationary maximizing family chooses input mass converging
to 1/2 at the noiseless endpoint, although x(p) itself converges to 1. -/
theorem scalarOptimizer_m_tendsto_half {x : ℝ → ℝ}
    (hOpt : ∀ᶠ p in 𝓝[<] (1:ℝ), p ∈ Ico (1/2:ℝ) 1 ∧ x p ∈ Ioo p 1 ∧
      scalarCapacityValue p = biasedObjective p (x p) ∧
      Real.exp (Real.binEntropy p)*beadPower p 1 (x p) = x p*(1-x p)/(x p-p)) :
    Tendsto (fun p => (x p-p)/(1-p)) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)/2)) := by
  let m p := (x p-p)/(1-p)
  let k p := m p/x p
  have hx : Tendsto x (𝓝[<] (1:ℝ)) (𝓝 1) :=
    scalarOptimizer_x_tendsto_one (hOpt.mono (fun _ h => ⟨h.2.1.1.le,h.2.1.2.le⟩))
  have hC : Tendsto (fun p => Real.log (scalarCapacityValue p)) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) :=
    (Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp scalarCapacityValue_tendsto_one
  have hCX : Tendsto (fun p => Real.log (scalarCapacityValue p)/x p) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) := by
    have hh := hC.div hx one_ne_zero
    change Tendsto (fun p => Real.log (scalarCapacityValue p)/x p) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2 / 1)) at hh
    simpa only [div_one] using hh
  have hdata : ∀ᶠ p in 𝓝[<] (1:ℝ), k p ∈ Icc (0:ℝ) 1 ∧
      Real.binEntropy (k p) = Real.log (scalarCapacityValue p)/x p ∧ x p*k p = m p := by
    filter_upwards [hOpt] with p hp
    obtain ⟨hp,hx,hC,hstat⟩ := hp
    have hp0 : 0 < p := by linarith [hp.1]
    have hx0 := hp0.trans hx.1
    have ⟨hm0,hm1,hmx,hv⟩ := scalar_optimum_entropy hp0 hp.2 hx.1 hx.2 hstat
    change 0 < m p at hm0
    change m p < 1 at hm1
    change p+(1-p)*m p=x p at hmx
    have hmx' : m p ≤ x p := by
      have h : 0 ≤ p*(1-m p) := mul_nonneg hp0.le (sub_nonneg.mpr hm1.le)
      linarith only [h,hmx]
    have hk : k p ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hm0.le hx0.le, (div_le_iff₀ hx0).mpr (by linarith only [hmx'])⟩
    unfold biasedObjective at hC
    rw [← hC] at hv
    rw [local_mass_entropy hp0 hp.2 hm0 hm1,coherentScalar_conditional hp0 hp.2 hm0 hm1,hmx] at hv
    refine ⟨hk, ?_, ?_⟩
    · apply (eq_div_iff hx0.ne').2
      rw [mul_comm]
      exact hv
    · unfold k
      field_simp [hx0.ne']
  have hB : Tendsto (fun p => Real.binEntropy (k p)) (𝓝[<] (1:ℝ)) (𝓝 (Real.log 2)) :=
    Tendsto.congr' (hdata.mono (fun _ h => h.2.1.symm)) hCX
  have hK := binEntropy_tendsto_maximizer (hdata.mono (fun _ h => h.1)) hB
  have hM : Tendsto (fun p => x p*k p) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)/2)) := by
    simpa only [Pi.mul_apply,one_mul] using hx.mul hK
  exact Tendsto.congr' (hdata.mono (fun _ h => h.2.2)) hM

#print axioms scalarOptimizer_m_tendsto_half
end HeterogeneousPlatypus
