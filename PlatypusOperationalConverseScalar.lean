module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
This file checks the scalar part of a *weak operational converse*, not
the quantum facts that instantiate it. In particular the Bell-measurement
relative-entropy inequality, its reference probability, the decoder DPI,
and the pure-branch coherent-information identity are separate inputs.
Logarithms are natural; distance/fidelity conventions are not hidden:
`F` is the success probability of the Bell projector.
-/
namespace HeterogeneousPlatypus.OperationalConverse

open Finset Set Filter
open scoped Topology

noncomputable def bernoulliRelEnt (F q : ℝ) : ℝ :=
  F * (Real.log F - Real.log q) +
  (1-F) * (Real.log (1-F) - Real.log (1-q))

/-- For a Bell test whose reference success probability is `1/M²`.
The endpoint `F=1` is admitted (`0 * Real.log 0` is zero). -/
theorem bell_test_relative_entropy_lower {M F : ℝ} (hM : 1 < M) (hF : F ≤ 1) :
    2*F*Real.log M - Real.binEntropy F ≤ bernoulliRelEnt F (M^2)⁻¹ := by
  have hM2 : 1 < M^2 := by nlinarith
  have hq : (M^2)⁻¹ < 1 := (inv_lt_one₀ (by linarith)).2 hM2
  have hlog : Real.log (1-(M^2)⁻¹) ≤ 0 := by
    apply Real.log_nonpos (sub_nonneg.mpr hq.le)
    exact sub_le_self _ (inv_nonneg.mpr (sq_nonneg _))
  unfold bernoulliRelEnt Real.binEntropy
  simp only [Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hF) hlog
  linarith only [h]

/-- The high fidelity flag is a Bell acceptance probability, not its
square root. `post` and `pre` are the coherent information after and
before decoding for a pure input purification branch. The measured DPI
input is recorded separately from the decoder DPI input. -/
theorem finite_block_bell_converse
    {n : ℕ} {M ε F pre post C : ℝ}
    (hM : 1 ≤ M) (hε : ε ∈ Icc (0:ℝ) (1/2))
    (hF : F ∈ Icc (0:ℝ) 1) (hfid : 1-ε ≤ F)
    (hC : 0 ≤ C)
    (hMax : pre ≤ (n:ℝ)*C) (hDec : post ≤ pre)
    (hMeasured : 1 < M → bernoulliRelEnt F (M^2)⁻¹ ≤ post+Real.log M) :
    (1-2*ε)*Real.log M ≤ (n:ℝ)*C + Real.binEntropy ε := by
  by_cases H : M = 1
  · rw [H,Real.log_one,mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (Real.binEntropy_nonneg hε.1 (hε.2.trans (by norm_num)))
  · have hM' : 1 < M := lt_of_le_of_ne hM (Ne.symm H)
    have hD := (bell_test_relative_entropy_lower hM' hF.2).trans (hMeasured hM')
    have hF' : Real.binEntropy F ≤ Real.binEntropy ε := by
      rw [← Real.binEntropy_one_sub F]
      exact Real.binEntropy_strictMonoOn.monotoneOn ⟨sub_nonneg.mpr hF.2,by
          rw [← one_div]; linarith [hε.2]⟩
        ⟨hε.1,by rw [← one_div]; exact hε.2⟩ (by linarith)
    have hh := mul_le_mul_of_nonneg_right (show 1-ε ≤ F from hfid)
      (Real.log_nonneg hM)
    linarith only [hD,hF',hh,hDec,hMax]

/-- A normalized finite decomposition of acceptance probabilities has
at least one positive-mass branch at least as good as the total target.
The branch is a witness for the upper bound, not an operational decoder. -/
theorem choose_positive_fidelity_branch {ι : Type*} [Fintype ι]
    (w f : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {F : ℝ} (hF : F ≤ ∑ i, w i*f i) :
    ∃ i, 0 < w i ∧ F ≤ f i := by
  classical
  by_contra! H
  have hpoint (i : ι) : w i*f i ≤ w i*F := by
    by_cases h : 0 < w i
    · exact mul_le_mul_of_nonneg_left (H i h).le (hw0 i)
    · have hh : w i = 0 := le_antisymm (le_of_not_gt h) (hw0 i)
      simp [hh]
  have hpos : ∃ i, 0 < w i := by
    by_contra! hh
    have hz (i : ι) : w i = 0 := le_antisymm (hh i) (hw0 i)
    simp [hz] at hw1
  obtain ⟨k,hk⟩ := hpos
  have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset ι))
    (fun i _ => hpoint i) ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left (H k hk) hk⟩
  rw [← Finset.sum_mul,hw1,one_mul] at hs
  exact (not_lt_of_ge hF) hs

/-- Any fixed claimed rate eventually not exceeding the achieved block
rates (and hence any usual vanishing-error achievable rate) is at most C.
The index filter is arbitrary and nontrivial. Positive block length is
an eventual assumption; the finite-block lemma itself allowed n=0. -/
theorem weak_converse_of_block_bounds
    {α : Type*} {l : Filter α} [NeBot l] {n : α → ℕ}
    {ε M : α → ℝ} {r C : ℝ}
    (hεlim : Tendsto ε l (𝓝 0))
    (hN : Tendsto (fun a => ((n a : ℝ))⁻¹) l (𝓝 0))
    (hdata : ∀ᶠ a in l, 0 < n a ∧ ε a ∈ Icc (0:ℝ) (1/2) ∧
      r ≤ Real.log (M a)/(n a:ℝ) ∧
      (1-2*ε a)*Real.log (M a) ≤ (n a:ℝ)*C+Real.binEntropy (ε a)) :
    r ≤ C := by
  have hL : Tendsto (fun a => (1-2*ε a)*r) l (𝓝 r) := by
    have h : Tendsto (fun a => (1-2*ε a)*r) l (𝓝 ((1-2*0)*r)) :=
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hεlim)).mul tendsto_const_nhds
    simpa using h
  have hR : Tendsto (fun a => C+Real.log 2*((n a:ℝ)⁻¹)) l (𝓝 C) := by
    have hh : Tendsto (fun a => C+Real.log 2*((n a:ℝ)⁻¹)) l (𝓝 (C+Real.log 2*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hN)
    simpa using hh
  apply le_of_tendsto_of_tendsto hL hR
  filter_upwards [hdata] with a ha
  obtain ⟨hn,hε,hr,hBlock⟩ := ha
  have hn' : 0 < (n a:ℝ) := by exact_mod_cast hn
  have hF : 0 ≤ 1-2*ε a := by linarith [hε.2]
  have hB := (le_div_iff₀ hn').mp hr
  have ht := mul_le_mul_of_nonneg_left hB hF
  have hu : Real.binEntropy (ε a) ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hv : (1-2*ε a)*r*(n a:ℝ) ≤ C*(n a:ℝ)+Real.log 2 := by
    linarith only [ht,hBlock,hu]
  calc
    _ ≤ (C*(n a:ℝ)+Real.log 2)/(n a:ℝ) := (le_div_iff₀ hn').mpr hv
    _ = _ := by field_simp [hn'.ne']

#print axioms bell_test_relative_entropy_lower
#print axioms finite_block_bell_converse
#print axioms choose_positive_fidelity_branch
#print axioms weak_converse_of_block_bounds
end HeterogeneousPlatypus.OperationalConverse
