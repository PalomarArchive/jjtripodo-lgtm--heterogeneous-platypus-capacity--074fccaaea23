module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HeterogeneousPlatypus

theorem gibbs_compression_probability_bound {Ω : Type*} [Nonempty Ω]
    (loss : Ω → ℝ) {G c : ℝ} (hc : 0 < c)
    (hGibbs : sInf (Set.range loss) = -Real.log G)
    (hDPI : ∀ ω, -Real.log c ≤ loss ω) : G ≤ c := by
  have ht := le_csInf (Set.range_nonempty loss) (fun z ⟨ω, hω⟩ => hω ▸ hDPI ω)
  rw [hGibbs] at ht
  by_contra! h
  linarith [Real.log_lt_log hc h]

theorem gibbs_variational_convex {V Ω : Type*} [Add V] [SMul ℝ V]
    (pair : Ω → V → ℝ) (ent : Ω → ℝ) (Z : V → ℝ)
    (hattain : ∀ X, ∃ ω, Z X = pair ω X + ent ω)
    (hupper : ∀ X ω, pair ω X + ent ω ≤ Z X)
    (haffine : ∀ (ω : Ω) (a : ℝ) (X Y : V),
      pair ω (a • X + (1 - a) • Y) = a * pair ω X + (1-a) * pair ω Y)
    (X Y : V) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Z (a • X + (1 - a) • Y) ≤ a * Z X + (1 - a) * Z Y := by
  obtain ⟨ω, hω⟩ := hattain (a • X + (1 - a) • Y)
  rw [hω, haffine]
  have h1 := mul_le_mul_of_nonneg_left (hupper X ω) ha
  have h2 := mul_le_mul_of_nonneg_left (hupper Y ω) (sub_nonneg.mpr ha')
  linarith

theorem biased_likelihood_bound {p x g0 gv G : ℝ}
    (hp : 1/2 ≤ p) (hp1 : p ≤ 1) (hx : 0 < x) (hx1 : x < 1)
    (hg0 : 0 ≤ g0) (hgv : 0 ≤ gv)
    (h0 : g0 ≤ (x * (1-x)) ^ (1/2 : ℝ)) (hv : gv ≤ x)
    (hG : G ≤ g0 ^ (2 * (1-p)) * gv ^ (2*p-1)) :
    G ≤ x ^ p * (1-x) ^ (1-p) := by
  have hp0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2p : 0 ≤ 2*p-1 := by linarith
  have hy : 0 < 1 - x := sub_pos.mpr hx1
  refine hG.trans ((mul_le_mul (Real.rpow_le_rpow hg0 h0 (by linarith))
    (Real.rpow_le_rpow hgv hv h2p) (Real.rpow_nonneg hgv _) (Real.rpow_nonneg (by positivity) _)).trans_eq ?_)
  rw [← Real.rpow_mul (mul_nonneg hx.le hy.le),
    show (1/2 : ℝ) * (2 * (1-p)) = 1-p by ring,
    Real.mul_rpow hx.le hy.le, mul_right_comm, ← Real.rpow_add hx,
    show 1-p+(2*p-1)=p by ring]

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.gibbs_compression_probability_bound
#print axioms HeterogeneousPlatypus.gibbs_variational_convex
#print axioms HeterogeneousPlatypus.biased_likelihood_bound
