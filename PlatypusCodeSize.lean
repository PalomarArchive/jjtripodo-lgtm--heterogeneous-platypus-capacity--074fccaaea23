module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace PlatypusCodeSize
open Filter
open scoped Topology

theorem eventually_exponential_codeSize {R R₂ η δ : ℝ}
    (hR : 0 < R) (hRR : R < R₂) (hη : 0 < η) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      let M := ⌈Real.exp ((n : ℝ)*R)⌉₊
      let L := Real.exp ((n:ℝ)*R₂)
      0 < M ∧ (n:ℝ)*R ≤ Real.log (M:ℝ) ∧ (M:ℝ) ≤ L ∧
        Real.sqrt ((M:ℝ)/L) + 1/((n:ℝ)*η^2) ≤ δ := by
  let b (n : ℕ) := 2 * Real.exp ((R-R₂)*(n:ℝ))
  have hneg : R-R₂ < 0 := sub_neg.mpr hRR
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hneg)).const_mul 2
  have hsqrt : Tendsto (fun n => Real.sqrt (b n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hb
  have hinv : Tendsto (fun n : ℕ => 1/((n:ℝ)*η^2)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < η^2))
  have herr : Tendsto (fun n : ℕ => Real.sqrt (b n) + 1/((n:ℝ)*η^2)) atTop (𝓝 0) := by
    simpa using hsqrt.add hinv
  filter_upwards [hb.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),herr.eventually (gt_mem_nhds hδ)] with n hn he
  let u := Real.exp ((n:ℝ)*R)
  let L := Real.exp ((n:ℝ)*R₂)
  let M := ⌈u⌉₊
  have hu : 0 < u := Real.exp_pos _
  have hL : 0 < L := Real.exp_pos _
  have hu1 : 1 ≤ u := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hR.le)
  have hm : (M:ℝ) ≤ 2*u := by
    have hh := Nat.ceil_lt_add_one hu.le
    change (M:ℝ) < u+1 at hh
    linarith
  have hml : (M:ℝ)/L ≤ b n := by
    refine (div_le_div_of_nonneg_right hm hL.le).trans_eq ?_
    dsimp [b,u,L]
    rw [mul_div_assoc,← Real.exp_sub]
    congr 2
    ring
  have hx : 0 < M := Nat.one_le_ceil_iff.mpr hu
  have hrate : (n:ℝ)*R ≤ Real.log (M:ℝ) := by
    have hh := Real.log_le_log hu (Nat.le_ceil u)
    simpa [u,M] using hh
  refine ⟨hx,hrate,?_,?_⟩
  · exact (div_le_one hL).mp (hml.trans hn.le)
  · exact (add_le_add (Real.sqrt_le_sqrt hml) le_rfl).trans he.le

#print axioms eventually_exponential_codeSize
end PlatypusCodeSize
