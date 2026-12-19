module

public import PlatBiasedLogit
public import PlatHeterogeneousClock
public import Mathlib.Topology.Algebra.Monoid

@[expose] public section

namespace HeterogeneousPlatypus
open Finset Filter Set
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar solver with actual distinct physical clocks, taking
matrix entropy and single-site erasure equalities as explicit inputs. -/
theorem biased_scalar_partition_antitone
    (p a : ι → ℝ) (T E : Finset ι → ℝ → ℝ)
    (G X : Finset ι → ι → ℝ → ℝ)
    (hp : ∀ i, 1/2 ≤ p i) (ha : ∀ i, 0 < a i)
    (hpa : ∀ i, p i < scalarClockX (a i) 0)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * (G S i t)^(1-t))
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, Real.binEntropy (X S i t)) ≤ E S t)
    (hX : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → X S i t ∈ Icc (p i) 1)
    (hG : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → beadPower (p i) 1 (X S i t) = G S i t) :
    AntitoneOn (fun t => clockPartition (fun i => biasedW (p i) (a i)) T t /
      (∏ i, biasedD (p i) (a i) t)) (Ioo (0:ℝ) 1) := by
  have hw t ht i := biasedClock_ready (hp i) (ha i).le (hpa i) (t := t) ht
  apply clockPartition_antitone (fun i => biasedW (p i) (a i)) (fun i => biasedD (p i) (a i))
    (fun i => biasedDW (p i) (a i)) (fun i => biasedC (p i) (a i)) T E
    (fun S i t => (G S i t)^(1-t)) (fun S i t => Real.binEntropy (X S i t))
  · exact fun t ht i => (hw t ht i).2.2.1
  · exact fun t ht i => (hw t ht i).1
  · exact fun t ht i => (hw t ht i).2.2.2.1
  · exact fun t ht i => (hw t ht i).2.1
  · exact hT
  · exact hT0
  · exact hpair
  · exact hE
  · intro t ht S i hi
    exact (hw t ht i).2.2.2.2 (G S i t) (X S i t) (hX t ht S i hi) (hG t ht S i hi)

noncomputable def endpointD (p a : ℝ) : ℝ :=
  Real.exp a*(1-p)/(scalarClockX a 0-p)

noncomputable def endpointW (p a : ℝ) : ℝ :=
  Real.exp (-(2*p-1)*a)*(endpointD p a-Real.exp a)

theorem endpointD_pos {p a : ℝ} (hp : p < scalarClockX a 0) : 0 < endpointD p a :=
  div_pos (mul_pos (Real.exp_pos _) (sub_pos.mpr (hp.trans (scalarClockX_pos_lt_one a 0).2)))
    (sub_pos.mpr hp)

theorem biasedClock_zero_limits {p a : ℝ} (hp : p < scalarClockX a 0) :
    Tendsto (biasedD p a) (𝓝[>] (0:ℝ)) (𝓝 (biasedD p a 0)) ∧
    Tendsto (biasedW p a) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨hD,hW,_⟩ := biased_clock_derivatives (α := Real.exp (-(2*p-1)*a))
    (p := p) (x0 := scalarClockX a 0) (t := 0)
    (scalarClockL_derivative a zero_lt_one)
    (scalarClockX_derivative a zero_lt_one) hp.ne' hp.ne'
  change HasDerivAt (biasedD p a) _ 0 at hD
  change HasDerivAt (biasedW p a) _ 0 at hW
  have B := hW.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rw [(biasedClock_at_zero hp).1] at B
  exact ⟨hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,B⟩

theorem clockPartition_tendsto {w : ι → ℝ → ℝ} {T : Finset ι → ℝ → ℝ}
    {l : Filter ℝ} {w₀ : ι → ℝ} {T₀ : Finset ι → ℝ}
    (hw : ∀ i, Tendsto (w i) l (𝓝 (w₀ i)))
    (hT : ∀ S, Tendsto (T S) l (𝓝 (T₀ S))) :
    Tendsto (clockPartition w T) l (𝓝 (∑ S, (∏ i ∈ Finset.univ \ S,w₀ i) * T₀ S)) := by
  unfold clockPartition clockWeight
  exact tendsto_finsetSum _ (fun S _ =>
    (tendsto_finsetProd (Finset.univ \ S) (fun i _ => hw i)).mul (hT S))

theorem clockPartition_zero_sum (T₀ : Finset ι → ℝ) :
    (∑ S, (∏ _i ∈ (Finset.univ \ S), (0:ℝ)) * T₀ S) = T₀ Finset.univ := by
  rw [Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hS
    have hn : (Finset.univ \ S).Nonempty :=
      Finset.sdiff_nonempty.mpr (fun hs => hS (Finset.Subset.antisymm (Finset.subset_univ S) hs))
    obtain ⟨i,hi⟩ := hn
    rw [Finset.prod_eq_zero hi rfl,zero_mul]
  · simp

theorem end_order_antitone {F : ℝ → ℝ} {l r : ℝ}
    (hF : AntitoneOn F (Ioo (0:ℝ) 1))
    (h0 : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 l))
    (h1 : Tendsto F (𝓝[<] (1:ℝ)) (𝓝 r)) : r ≤ l := by
  let m : ℝ := 1/2
  have hm : m ∈ Ioo (0:ℝ) 1 := ⟨by norm_num [m], by norm_num [m]⟩
  have hM0 : F m ≤ l := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds h0
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hm.1).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t ht0 htm
    exact hF ⟨ht0,htm.trans hm.2⟩ hm htm.le
  have hM1 : r ≤ F m := by
    apply le_of_tendsto_of_tendsto h1 tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hm.2).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with t ht1 hmt
    exact hF hm ⟨hm.1.trans hmt,ht1⟩ hmt.le
  exact hM1.trans hM0

#print axioms biased_scalar_partition_antitone
#print axioms biasedClock_zero_limits
#print axioms clockPartition_tendsto
#print axioms clockPartition_zero_sum
#print axioms end_order_antitone

/-- Heterogeneous scalar flow including both exact endpoint products.
Thermal matrix operations enter only through the displayed assumptions. -/
theorem biased_scalar_tensor_bound
    (p a : ι → ℝ) (T E : Finset ι → ℝ → ℝ)
    (G X : Finset ι → ι → ℝ → ℝ) (T₀ T₁ : Finset ι → ℝ)
    (hp : ∀ i, 1/2 ≤ p i) (ha : ∀ i, 0 < a i)
    (hpa : ∀ i, p i < scalarClockX (a i) 0)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * (G S i t)^(1-t))
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, Real.binEntropy (X S i t)) ≤ E S t)
    (hX : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → X S i t ∈ Icc (p i) 1)
    (hG : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → beadPower (p i) 1 (X S i t) = G S i t)
    (ht0 : ∀ S, Tendsto (T S) (𝓝[>] (0:ℝ)) (𝓝 (T₀ S)))
    (ht1 : ∀ S, Tendsto (T S) (𝓝[<] (1:ℝ)) (𝓝 (T₁ S))) :
    (∑ S, (∏ i ∈ Finset.univ \ S,endpointW (p i) (a i)) * T₁ S) ≤
      T₀ Finset.univ * ∏ i, (scalarClockX (a i) 0 +
        endpointW (p i) (a i) * beadPower (p i) 1 (scalarClockX (a i) 0)) := by
  let W i := biasedW (p i) (a i)
  let D i := biasedD (p i) (a i)
  let D₀ i := D i 0
  let D₁ i := endpointD (p i) (a i)
  let W₁ i := endpointW (p i) (a i)
  have hD0 : ∀ i, Tendsto (D i) (𝓝[>] (0:ℝ)) (𝓝 (D₀ i)) :=
    fun i => (biasedClock_zero_limits (hpa i)).1
  have hW0 : ∀ i, Tendsto (W i) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    fun i => (biasedClock_zero_limits (hpa i)).2
  have hD1 : ∀ i, Tendsto (D i) (𝓝[<] (1:ℝ)) (𝓝 (D₁ i)) :=
    fun i => (biasedClock_right_limits (ha i) (hpa i)).1
  have hW1 : ∀ i, Tendsto (W i) (𝓝[<] (1:ℝ)) (𝓝 (W₁ i)) :=
    fun i => (biasedClock_right_limits (ha i) (hpa i)).2
  have hDP0 : 0 < ∏ i, D₀ i := by
    apply Finset.prod_pos
    intro i _
    change 0 < biasedD (p i) (a i) 0
    rw [(biasedClock_at_zero (hpa i)).2]
    exact div_pos (Real.exp_pos _) (scalarClockX_pos_lt_one _ _).1
  have hDP1 : 0 < ∏ i, D₁ i := Finset.prod_pos (fun i _ => endpointD_pos (hpa i))
  have hF0 := clockPartition_tendsto hW0 ht0
  rw [clockPartition_zero_sum] at hF0
  have hF1 := clockPartition_tendsto hW1 ht1
  have hq0 := hF0.div (tendsto_finsetProd Finset.univ (fun i _ => hD0 i)) hDP0.ne'
  have hq1 := hF1.div (tendsto_finsetProd Finset.univ (fun i _ => hD1 i)) hDP1.ne'
  have ho := end_order_antitone
    (biased_scalar_partition_antitone p a T E G X hp ha hpa hT hT0 hpair hE hX hG) hq0 hq1
  have hprod : (∏ i, D₁ i) / (∏ i, D₀ i) =
      ∏ i, (scalarClockX (a i) 0 + W₁ i * beadPower (p i) 1 (scalarClockX (a i) 0)) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun i _ => (biasedClock_endpoint_normalization (hpa i)).1)
  change (∑ S, (∏ i ∈ Finset.univ \ S,W₁ i) * T₁ S) ≤ _
  rw [← hprod]
  have hc := (div_le_div_iff₀ hDP1 hDP0).mp ho
  rw [← mul_div_assoc]
  exact (le_div_iff₀ hDP0).mpr hc

#print axioms biased_scalar_tensor_bound
end HeterogeneousPlatypus
