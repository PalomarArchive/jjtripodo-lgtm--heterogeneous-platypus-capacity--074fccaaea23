module

public import PlatBiasedLogit
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace HeterogeneousPlatypus

theorem biasedBead_strictAntiOn {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1) :
    StrictAntiOn (beadPower p 1) (Set.Icc p 1) := by
  have hp0 : 0 ≤ p := by linarith
  have hcont : Continuous (beadPower p 1) := by
    unfold beadPower
    exact (Real.continuous_rpow_const (mul_nonneg hp0 zero_le_one)).mul
      ((Real.continuous_rpow_const (mul_nonneg (sub_nonneg.mpr hp1.le) zero_le_one)).comp
        (continuous_const.sub continuous_id))
  let d (z : ℝ) := beadPower p 1 z * 1 * ((p-z)/(z*(1-z)))
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc p 1) hcont.continuousOn (f' := d)
  · intro z hz
    rw [interior_Icc] at hz
    have hz0 : 0 < z := by linarith [hz.1]
    exact (hasDerivAt_beadPower (p := p) (r := 1) hz0 (sub_pos.mpr hz.2)).hasDerivWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hz0 : 0 < z := by linarith [hz.1]
    have hz1 : 0 < 1-z := sub_pos.mpr hz.2
    have hb : 0 < beadPower p 1 z := by
      rw [beadPower_eq_exp hz0 hz1]
      positivity
    exact mul_neg_of_pos_of_neg (mul_pos hb one_pos) (div_neg_of_neg_of_pos
      (sub_neg.mpr hz.1) (mul_pos hz0 hz1))

/-- Increasing-convex budget in preimage coordinates, with both endpoint
cases kept explicit. This is the monotone Jensen step in the all-site
entropy induction, not a matrix statement. -/
theorem bead_entropy_jensen_mono {p u v y : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1)
    (hu : u ∈ Set.Icc p 1) (hv : v ∈ Set.Icc p 1) (hy : y ∈ Set.Icc p 1)
    (hg : beadPower p 1 y ≤ (beadPower p 1 u+beadPower p 1 v)/2) :
    Real.binEntropy y ≤ (Real.binEntropy u + Real.binEntropy v)/2 := by
  by_cases hyp : y = p
  · subst y
    have hs := biasedBead_strictAntiOn hp hp1
    have hpu : beadPower p 1 u ≤ beadPower p 1 p := hs.antitoneOn ⟨le_rfl,hp1.le⟩ hu hu.1
    have hpv : beadPower p 1 v ≤ beadPower p 1 p := hs.antitoneOn ⟨le_rfl,hp1.le⟩ hv hv.1
    have hpu' : beadPower p 1 u = beadPower p 1 p := by linarith only [hg,hpu,hpv]
    have hpv' : beadPower p 1 v = beadPower p 1 p := by linarith only [hg,hpu,hpv]
    have hup : u = p := hs.injOn hu ⟨le_rfl,hp1.le⟩ hpu'
    have hvp : v = p := hs.injOn hv ⟨le_rfl,hp1.le⟩ hpv'
    rw [hup,hvp]
    ring_nf
    exact le_rfl
  · by_cases hy1 : y = 1
    · subst y
      rw [Real.binEntropy_one]
      exact div_nonneg (add_nonneg (Real.binEntropy_nonneg (by linarith [hu.1]) hu.2)
        (Real.binEntropy_nonneg (by linarith [hv.1]) hv.2)) (by norm_num)
    · have hy' : y ∈ Set.Ioo p 1 := ⟨lt_of_le_of_ne hy.1 (Ne.symm hyp), lt_of_le_of_ne hy.2 hy1⟩
      have hU := heterogeneous_bead_tangent hp zero_lt_one le_rfl hu hy'
      have hV := heterogeneous_bead_tangent hp zero_lt_one le_rfl hv hy'
      have hK : 0 ≤ tangentSlope p 1 y := by unfold tangentSlope; positivity
      have hH := mul_le_mul_of_nonneg_left hg hK
      linarith only [hU,hV,hH]

#print axioms biasedBead_strictAntiOn
#print axioms bead_entropy_jensen_mono

/-- Parameter-preserving entropy induction: the bias at each surviving
site travels unchanged down both post-measurement branches. -/
theorem heterogeneous_entropy_budget_iterate {State : ℕ → Type*}
    (E : ∀ n, State n → ℝ)
    (x : ∀ n, (Fin n → ℝ) → State n → Fin n → ℝ)
    (h0 : ∀ ρ, 0 ≤ E 0 ρ)
    (hd : ∀ n (p : Fin n → ℝ), (∀ i, p i ∈ Set.Ico (1/2) 1) →
      ∀ ρ j, x n p ρ j ∈ Set.Icc (p j) 1)
    (hs : ∀ n (p : Fin (n+1) → ℝ), (∀ i, p i ∈ Set.Ico (1/2) 1) →
      ∀ ρ : State (n+1), ∃ σ τ : State n,
        Real.binEntropy (x (n+1) p ρ 0) ≤ E (n+1) ρ-(E n σ+E n τ)/2 ∧
        ∀ j : Fin n, beadPower (p j.succ) 1 (x (n+1) p ρ j.succ) ≤
          (beadPower (p j.succ) 1 (x n (fun i => p i.succ) σ j) +
           beadPower (p j.succ) 1 (x n (fun i => p i.succ) τ j))/2) :
    ∀ n (p : Fin n → ℝ), (∀ i, p i ∈ Set.Ico (1/2) 1) →
      ∀ ρ : State n, (∑ j, Real.binEntropy (x n p ρ j)) ≤ E n ρ := by
  intro n
  induction n with
  | zero =>
    intro p _ ρ
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using h0 ρ
  | succ n ih =>
    intro p hp ρ
    obtain ⟨σ,τ,hlocal,hsurvive⟩ := hs n p hp ρ
    let q (i : Fin n) := p i.succ
    have hq : ∀ i, q i ∈ Set.Ico (1/2) 1 := fun i => hp i.succ
    have hm := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      bead_entropy_jensen_mono (hp j.succ).1 (hp j.succ).2
        (hd n q hq σ j) (hd n q hq τ j) (hd (n+1) p hp ρ j.succ) (hsurvive j))
    rw [← Finset.sum_div, Finset.sum_add_distrib] at hm
    rw [Fin.sum_univ_succ]
    linarith only [ih q hq σ, ih q hq τ, hm, hlocal]

#print axioms heterogeneous_entropy_budget_iterate
end HeterogeneousPlatypus
