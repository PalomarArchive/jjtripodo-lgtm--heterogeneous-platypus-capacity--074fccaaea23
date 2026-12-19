module

public import PlatypusFiniteHashVariance
public import PlatypusMarkLaw

@[expose] public section

open Finset
namespace PlatypusFiniteTrimTV
open HeterogeneousPlatypus PlatypusBalancedBins

variable {X Z : Type*} [Fintype X] [Fintype Z]
variable {M : ℕ}

/-- L1 difference between balanced code-bin/mark law and uniform-bin × mark marginal. -/
noncomputable def jointError (h : X → Fin M) (w : X → Z → ℝ) : ℝ :=
  ∑ z, ∑ j, |pushHash h (fun x => w x z) j - (∑ x, w x z)/(M : ℝ)|

omit [Fintype Z] in
theorem errorOnMarks_le_two_mass (hM : 0 < M) (h : X → Fin M)
    (w : X → Z → ℝ) (hw : ∀ x z, 0 ≤ w x z) (z : Z) :
    (∑ j, |pushHash h (fun x => w x z) j - (∑ x, w x z)/(M : ℝ)|) ≤
      2 * ∑ x, w x z := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hmarg : 0 ≤ (∑ x, w x z)/(M : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun x _ => hw x z) hm.le
  have hpush (j : Fin M) : 0 ≤ pushHash h (fun x => w x z) j := by
    unfold pushHash
    exact Finset.sum_nonneg (fun x _ => by split <;> simp [hw])
  calc
    _ ≤ ∑ j, (pushHash h (fun x => w x z) j + (∑ x, w x z)/(M : ℝ)) :=
      Finset.sum_le_sum fun j _ => by
        rw [abs_le]
        constructor
        · linarith only [hpush j]
        · linarith only [hmarg]
    _ = _ := by
      rw [Finset.sum_add_distrib, pushHash_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring

variable {K : ℕ}
noncomputable def coin (M K : ℕ) : ℝ := 1 / Fintype.card (Equiv.Perm (Fin M × Fin K))

theorem uniform_coin_avg (M K : ℕ) :
    ∑ _ : Equiv.Perm (Fin M × Fin K), coin M K = 1 := by
  have h : 0 < Fintype.card (Equiv.Perm (Fin M × Fin K)) :=
    Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hn : (Fintype.card (Equiv.Perm (Fin M × Fin K)) : ℝ) ≠ 0 := by
    exact_mod_cast h.ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, coin]
  exact mul_one_div_cancel hn

theorem collision_avg (hM : 0 < M) (x y : Fin M × Fin K) (h : x ≠ y) :
    (∑ s : Equiv.Perm (Fin M × Fin K), if (s x).1 = (s y).1 then coin M K else 0) ≤
      1/(M : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, coin]
  rw [← Fintype.card_subtype, mul_one_div]
  exact collision_probability_bound hM x y h

theorem good_mark_L1 (hM : 0 < M)
    (w : Fin M × Fin K → Z → ℝ) (hw : ∀ x z, 0 ≤ w x z) (L : ℝ) (hL : 0 < L)
    (B : Z → ℝ) (hB : ∀ z, 0 ≤ B z) (hBmass : ∀ z, (∑ x, w x z) ≤ B z)
    (hBmax : ∀ x z, w x z ≤ B z / L) :
    ∑ s : Equiv.Perm (Fin M × Fin K), coin M K * jointError (fun x => (s x).1) w ≤
      Real.sqrt ((M : ℝ)/L) * ∑ z, B z := by
  have hMp : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have happ := weighted_hash_L1 (fun (s : Equiv.Perm (Fin M × Fin K)) (x : Fin M × Fin K) => (s x).1)
    (fun _ => coin M K) w (fun _ => by unfold coin; positivity) (uniform_coin_avg M K)
    hw (by simpa using hM) (by simpa using collision_avg (K := K) hM)
  simp only [Fintype.card_fin] at happ
  refine happ.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  have hh : (∑ x, (w x z)^2) ≤ B z * B z / L := by
    calc
      _ ≤ ∑ x, (B z / L) * w x z := by
        apply Finset.sum_le_sum
        intro x _
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hBmax x z) (hw x z)
      _ ≤ B z / L * B z := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hBmass z) (div_nonneg (hB z) hL.le)
      _ = _ := by ring
  have hh' : (M : ℝ) * ∑ x, (w x z)^2 ≤ ((M : ℝ)/L) * (B z)^2 := by
    calc
      _ ≤ (M : ℝ)*(B z*B z/L) := mul_le_mul_of_nonneg_left hh hMp
      _ = _ := by ring
  exact (Real.sqrt_le_sqrt hh').trans_eq (by
    rw [Real.sqrt_mul (div_nonneg hMp hL.le), Real.sqrt_sq (hB z)])


theorem trimmed_partition_of_envelope (hM : 0 < M)
    (w : Fin M × Fin K → Z → ℝ) (hw : ∀ x z, 0 ≤ w x z)
    (G : Z → Prop) [DecidablePred G] (L : ℝ) (hL : 0 < L) (B : Z → ℝ)
    (hB : ∀ z, 0 ≤ B z)
    (hBmass : ∀ z, G z → (∑ x, w x z) ≤ B z)
    (hBmax : ∀ x z, G z → w x z ≤ B z / L) :
    ∃ s : Equiv.Perm (Fin M × Fin K), jointError (fun x => (s x).1) w ≤
      Real.sqrt ((M : ℝ)/L) * (∑ z, B z) +
        2 * ∑ z, if G z then 0 else (∑ x, w x z) := by
  classical
  let wG (x : Fin M × Fin K) (z : Z) := if G z then w x z else 0
  let R : ℝ := 2 * ∑ z, if G z then 0 else (∑ x, w x z)
  let T : ℝ := Real.sqrt ((M : ℝ)/L) * (∑ z, B z)
  have hg := good_mark_L1 hM wG (fun x z => by dsimp [wG]; split <;> simp [hw])
    L hL B hB
      (fun z => by
        by_cases hz : G z
        · simpa [wG,hz] using hBmass z hz
        · simpa [wG,hz] using hB z)
      (fun x z => by
        by_cases hz : G z
        · simpa [wG,hz] using hBmax x z hz
        · simpa [wG,hz] using div_nonneg (hB z) hL.le)
  have hd (e : Equiv.Perm (Fin M × Fin K)) :
      jointError (fun x => (e x).1) w ≤ jointError (fun x => (e x).1) wG + R := by
    unfold jointError
    dsimp only [R]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    by_cases hz : G z
    · simp [wG, hz]
    · simpa [wG,hz,pushHash] using errorOnMarks_le_two_mass hM (fun x => (e x).1) w hw z
  have hc : 0 < coin M K := by
    unfold coin
    exact one_div_pos.mpr (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩))
  have hmean :
      (∑ s : Equiv.Perm (Fin M × Fin K), coin M K * jointError (fun x => (s x).1) w) ≤ T+R := by
    calc
      _ ≤ ∑ s : Equiv.Perm (Fin M × Fin K),
          coin M K * (jointError (fun x => (s x).1) wG+R) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hd s) hc.le
      _ = (∑ s : Equiv.Perm (Fin M × Fin K), coin M K * jointError (fun x => (s x).1) wG) + R := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, uniform_coin_avg, one_mul]
      _ ≤ _ := add_le_add_left hg _
  by_contra! H
  have hgt : (∑ s : Equiv.Perm (Fin M × Fin K), coin M K*(T+R)) <
      ∑ s : Equiv.Perm (Fin M × Fin K), coin M K * jointError (fun x => (s x).1) w := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty : (Finset.univ : Finset
      (Equiv.Perm (Fin M × Fin K))).Nonempty) fun s _ => ?_
    exact mul_lt_mul_of_pos_left (H s) hc
  rw [← Finset.sum_mul, uniform_coin_avg, one_mul] at hgt
  exact (not_lt_of_ge hmean) hgt

#print axioms trimmed_partition_of_envelope

section ActualTrimmed
variable {ι : Type*} [DecidableEq ι]

noncomputable def fullMarkMass (p : ℝ) (U z : Finset ι) (t : ℕ) : ℝ :=
  ∑ x ∈ U.powersetCard t, markLikelihood p t z x

theorem likelihood_nonnegative (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (t : ℕ) (z x : Finset ι) : 0 ≤ markLikelihood p t z x := by
  have h1 : 0 ≤ 1-p := sub_nonneg.mpr hp'
  unfold markLikelihood
  split <;> positivity

theorem fullMarkMass_formula (p : ℝ) (U z : Finset ι) (t : ℕ)
    (hzU : z ⊆ U) (hzt : z.card ≤ t) :
    fullMarkMass p U z t =
      (Nat.choose (U.card-z.card) (t-z.card) : ℝ) * (p^(t-z.card)*(1-p)^z.card) := by
  classical
  unfold fullMarkMass
  simp only [markLikelihood, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_filter_powersetCard_subset z U t hzU hzt]

/-- This is the retained *joint* probability, with denominator the retained
word count M K. No posterior support count for the retained class is supplied. -/
noncomputable def retainedWeight {U : Finset ι} {t : ℕ} {M K : ℕ}
    (p : ℝ) (E : Fin M × Fin K ↪ Finset ι) (x : Fin M × Fin K) (z : ↥U.powerset) : ℝ :=
  markLikelihood p t z.val (E x) / ((M*K : ℕ) : ℝ)

/-- Actual finite witness for a chosen subset of exactly M K type words.
Good marks are those with the supplied full type support floor. Bad marks
are always charged their actual retained probability mass. -/
theorem trimmed_Z_partition {U : Finset ι} {t M K : ℕ} (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hM : 0 < M) (hK : 0 < K)
    (E : Fin M × Fin K ↪ Finset ι) (hE : ∀ x, E x ∈ U.powersetCard t)
    (G : ↥U.powerset → Prop) [DecidablePred G] (L : ℝ) (hL : 0 < L)
    (hsize : ∀ (z : ↥U.powerset), G z → z.val.card ≤ t ∧
      L ≤ (Nat.choose (U.card-z.val.card) (t-z.val.card) : ℝ)) :
    ∃ s : Equiv.Perm (Fin M × Fin K),
      jointError (fun x => (s x).1) (retainedWeight (U := U) (t := t) p E) ≤
      Real.sqrt ((M : ℝ)/L) * (∑ z : ↥U.powerset, fullMarkMass p U z.val t / ((M*K : ℕ) : ℝ)) +
       2 * ∑ z : ↥U.powerset, if G z then 0 else
            (∑ x, retainedWeight (U := U) (t := t) p E x z) := by
  classical
  let D' : ℝ := ((M*K : ℕ) : ℝ)
  have hD : 0 < D' := by dsimp [D']; exact_mod_cast Nat.mul_pos hM hK
  let w := retainedWeight (U := U) (t := t) p E
  let B (z : ↥U.powerset) := fullMarkMass p U z.val t / D'
  have hw (x : Fin M × Fin K) (z : ↥U.powerset) : 0 ≤ w x z :=
    div_nonneg (likelihood_nonnegative p hp hp' t _ _) hD.le
  have hB (z : ↥U.powerset) : 0 ≤ B z :=
    div_nonneg (Finset.sum_nonneg fun x _ => likelihood_nonnegative p hp hp' t _ _) hD.le
  refine trimmed_partition_of_envelope hM w hw G L hL B hB ?_ ?_
  · intro z _
    change (∑ x, markLikelihood p t z.val (E x) / D') ≤ _
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hD.le)
    rw [← Finset.sum_map Finset.univ E (markLikelihood p t z.val)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (by intro x hx; obtain ⟨y,_,rfl⟩ := Finset.mem_map.mp hx; exact hE y)
      (fun a _ _ => likelihood_nonnegative p hp hp' t _ _)
  · intro x z hz
    obtain ⟨hzt,hzg⟩ := hsize z hz
    have hzU : z.val ⊆ U := Finset.mem_powerset.mp z.property
    have hBformula : fullMarkMass p U z.val t =
      (Nat.choose (U.card-z.val.card) (t-z.val.card) : ℝ) *
        (p^(t-z.val.card) * (1-p)^z.val.card) := fullMarkMass_formula p U z.val t hzU hzt
    change markLikelihood p t z.val (E x) / D' ≤ fullMarkMass p U z.val t / D' / L
    rw [hBformula, div_right_comm]
    apply div_le_div_of_nonneg_right _ hD.le
    apply (le_div_iff₀ hL).mpr
    by_cases hc : z.val ⊆ E x
    · unfold markLikelihood
      rw [ite_eq_left hc, mul_comm _ L]
      have h1 : 0 ≤ 1-p := sub_nonneg.mpr hp'
      exact mul_le_mul_of_nonneg_right hzg (by positivity)
    · simp only [markLikelihood, hc, ite_false, zero_mul]
      have h1 : 0 ≤ 1-p := sub_nonneg.mpr hp'
      positivity

#print axioms trimmed_Z_partition

/-- The marked likelihood, tested against an arbitrary function of mark weight.
The individual word is gone from the right-hand side as long as its type is t. -/
theorem fullMark_projection_mass {U x : Finset ι} {t : ℕ} (p : ℝ)
    (hx : x ∈ U.powersetCard t) (f : ℕ → ℝ) :
    (∑ z : ↥U.powerset, f z.val.card * markLikelihood p t z.val x) =
      ∑ j ∈ Finset.range (t+1), f j * PlatypusMarkLaw.pmf t (1-p) j := by
  classical
  obtain ⟨hxU,hxt⟩ := Finset.mem_powersetCard.mp hx
  rw [← Finset.sum_subtype U.powerset (fun _ => Iff.rfl) (fun z => f z.card * markLikelihood p t z x)]
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr hxU) (by
    intro z _ hz
    have hne : ¬ z ⊆ x := fun h => hz (Finset.mem_powerset.mpr h)
    simp [markLikelihood,hne])]
  trans ∑ z ∈ x.powerset, f z.card * (p^(t-z.card)*(1-p)^z.card)
  · apply Finset.sum_congr rfl
    intro z hz
    simp [markLikelihood,Finset.mem_powerset.mp hz]
  · rw [Finset.sum_powerset_apply_card (fun j => f j * (p^(t-j)*(1-p)^j)), hxt]
    apply Finset.sum_congr rfl
    intro j _
    simp only [nsmul_eq_mul,PlatypusMarkLaw.pmf,sub_sub_cancel]
    ring

theorem fullMark_normalization {U x : Finset ι} {t : ℕ} (p : ℝ)
    (hx : x ∈ U.powersetCard t) :
    ∑ z : ↥U.powerset, markLikelihood p t z.val x = 1 := by
  simpa only [one_mul,PlatypusMarkLaw.pmf_sum] using fullMark_projection_mass p hx (fun _ => 1)

theorem fullMark_total (p : ℝ) (U : Finset ι) (t : ℕ) :
    (∑ z : ↥U.powerset, fullMarkMass p U z.val t) = (U.card.choose t : ℝ) := by
  unfold fullMarkMass
  rw [Finset.sum_comm]
  calc
    _ = ∑ a ∈ U.powersetCard t, (1 : ℝ) := Finset.sum_congr rfl
      fun a ha => fullMark_normalization p ha
    _ = _ := by simp [Finset.card_powersetCard]

theorem retainedMark_atypical {U : Finset ι} {t M K : ℕ} (p a : ℝ)
    (E : Fin M × Fin K ↪ Finset ι) (hE : ∀ x, E x ∈ U.powersetCard t)
    (hM : 0 < M) (hK : 0 < K) :
    (∑ z : ↥U.powerset,
      if a ≤ |(z.val.card : ℝ)-(t:ℝ)*(1-p)| then
        ∑ x, retainedWeight (U := U) (t := t) p E x z else 0) =
      ∑ j ∈ (Finset.range (t+1)).filter (fun j : ℕ => a ≤ |(j:ℝ)-(t:ℝ)*(1-p)|),
        PlatypusMarkLaw.pmf t (1-p) j := by
  classical
  let f (j : ℕ) : ℝ := if a ≤ |(j:ℝ)-(t:ℝ)*(1-p)| then 1 else 0
  let D' : ℝ := ((M*K : ℕ) : ℝ)
  have hD : D' ≠ 0 := by dsimp [D']; exact_mod_cast (Nat.mul_pos hM hK).ne'
  have hm (z : ↥U.powerset) :
    (if a ≤ |(z.val.card : ℝ)-(t:ℝ)*(1-p)| then
      ∑ x, retainedWeight (U := U) (t := t) p E x z else 0) =
        ∑ x, (f z.val.card * markLikelihood p t z.val (E x)) / D' := by
    by_cases h : a ≤ |(z.val.card : ℝ)-(t:ℝ)*(1-p)|
    <;> simp [h, f, retainedWeight, D']
  rw [Finset.sum_congr rfl (fun z _ => hm z), Finset.sum_comm]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, fullMark_projection_mass p (hE _)]
  rw [Finset.sum_const]
  simp only [Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin]
  change (D' * _) * D'⁻¹ = _
  rw [mul_right_comm D', mul_inv_cancel₀ hD, one_mul]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : a ≤ |(j:ℝ)-(t:ℝ)*(1-p)| <;> simp [f,h]

#print axioms fullMark_normalization
#print axioms retainedMark_atypical

/-- Concrete finite constant-composition TV witness with K chosen by floor.
The probability law is the normalized retained joint law. The full type
cardinality is used only in the envelope and trim ratio. -/
theorem exists_floored_Z_partition {U : Finset ι} {t M : ℕ} (p a L : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (hL : 0 < L)
    (hM : 0 < M) (hMD : M ≤ U.card.choose t)
    (hsize : ∀ z : ↥U.powerset, |(z.val.card : ℝ)-(t:ℝ)*(1-p)| < a →
      z.val.card ≤ t ∧ L ≤ (Nat.choose (U.card-z.val.card) (t-z.val.card) : ℝ)) :
    let K := U.card.choose t / M
    ∃ (E : Fin M × Fin K ↪ Finset ι) (s : Equiv.Perm (Fin M × Fin K)),
      (∀ x, E x ∈ U.powersetCard t) ∧
      (jointError (fun x => (s x).1) (retainedWeight (U := U) (t := t) p E))/2 ≤
        (((U.card.choose t : ℕ) : ℝ) / ((M*K : ℕ) : ℝ)) *
          (Real.sqrt ((M : ℝ)/L)/2) + (t : ℝ)*(1-p)*p/a^2 := by
  classical
  dsimp only
  let K := U.card.choose t / M
  have hK : 0 < K := Nat.div_pos hMD hM
  have hc : Fintype.card (Fin M × Fin K) ≤ Fintype.card ↥(U.powersetCard t) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,Finset.card_powersetCard]
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  obtain ⟨E'⟩ := Function.Embedding.nonempty_of_card_le hc
  let E : Fin M × Fin K ↪ Finset ι := E'.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hE (x : Fin M × Fin K) : E x ∈ U.powersetCard t := (E' x).property
  let G (z : ↥U.powerset) := |(z.val.card : ℝ)-(t:ℝ)*(1-p)| < a
  obtain ⟨s, hs⟩ := trimmed_Z_partition p hp hp' hM hK E hE G L hL hsize
  refine ⟨E,s,hE,?_⟩
  have hbad : (∑ z : ↥U.powerset, if G z then 0 else
            (∑ x, retainedWeight (U := U) (t := t) p E x z)) ≤ (t : ℝ)*(1-p)*p/a^2 := by
    calc
      _ = ∑ z : ↥U.powerset,
          if a ≤ |(z.val.card : ℝ)-(t:ℝ)*(1-p)| then
            ∑ x, retainedWeight (U := U) (t := t) p E x z else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        unfold G
        split <;> simp_all
      _ = (∑ j ∈ (Finset.range (t+1)).filter (fun j : ℕ => a ≤ |(j:ℝ)-(t:ℝ)*(1-p)|),
        PlatypusMarkLaw.pmf t (1-p) j) := retainedMark_atypical p a E hE hM hK
      _ ≤ _ := by
        simpa only [sub_sub_cancel] using PlatypusMarkLaw.pmf_atypical_le t (1-p) a
          (sub_nonneg.mpr hp') (by linarith only [hp]) ha
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have hB : (∑ z : ↥U.powerset, fullMarkMass p U z.val t / ((M*K : ℕ) : ℝ)) =
      ((U.card.choose t : ℕ) : ℝ) / ((M*K : ℕ) : ℝ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul,fullMark_total]
  rw [hB] at hs
  nlinarith only [hs,hbad]

#print axioms exists_floored_Z_partition
end ActualTrimmed
end PlatypusFiniteTrimTV
