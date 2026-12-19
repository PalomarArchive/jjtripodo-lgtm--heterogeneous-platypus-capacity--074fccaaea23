module

public import PlatypusFiniteHashVariance
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace HeterogeneousPlatypus
open Finset

variable {J Z : Type*} [Fintype J] [Fintype Z]

noncomputable def markedOutputMass (u : J → Z → ℝ) (z : Z) : ℝ :=
  (∑ j, u j z)/(Fintype.card J : ℝ)

noncomputable def binDecoderFidelity (u : J → Z → ℝ) : ℝ :=
  ∑ z, ((∑ j, Real.sqrt (u j z))/(Fintype.card J : ℝ))^2

theorem conditionalBins_affinity_sq_le (u : J → Z → ℝ) (hJ : 0 < Fintype.card J)
    (hu : ∀ j z, 0 ≤ u j z) (hn : ∀ j, ∑ z, u j z = 1) :
    (∑ a : J × Z, Real.sqrt ((u a.1 a.2/(Fintype.card J : ℝ)) *
      (markedOutputMass u a.2/(Fintype.card J : ℝ))))^2 ≤ binDecoderFidelity u := by
  let m : ℝ := Fintype.card J
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hJ
  have hZ (z : Z) : 0 ≤ markedOutputMass u z :=
    div_nonneg (Finset.sum_nonneg (fun j _ => hu j z)) hm.le
  have hZ1 : ∑ z, markedOutputMass u z = 1 := by
    unfold markedOutputMass
    change (∑ z, (∑ j, u j z)/m) = _
    simp_rw [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact mul_inv_cancel₀ hm.ne'
  let v (z : Z) := (∑ j, Real.sqrt (u j z))/m
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Z => Real.sqrt (markedOutputMass u z)) v
  simp only [Real.sq_sqrt (hZ _), hZ1, one_mul] at hc
  have ha : (∑ a : J × Z, Real.sqrt ((u a.1 a.2/m) * (markedOutputMass u a.2/m))) =
      ∑ z, Real.sqrt (markedOutputMass u z) * v z := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [v]
    simp only [div_eq_mul_inv]
    rw [show Real.sqrt (markedOutputMass u z) * ((∑ j, Real.sqrt (u j z))*m⁻¹) =
      (∑ j, Real.sqrt (markedOutputMass u z) * Real.sqrt (u j z)*m⁻¹) by
      simp only [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]]
    apply Finset.sum_congr rfl
    intro j _
    have hmx : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
    rw [show u j z*m⁻¹*(markedOutputMass u z*m⁻¹) =
      (markedOutputMass u z * u j z)*(m⁻¹)^2 by ring,
      Real.sqrt_mul (mul_nonneg (hZ z) (hu j z)), Real.sqrt_sq hmx,
      Real.sqrt_mul (hZ z)]
  change (∑ a : J × Z, Real.sqrt ((u a.1 a.2/m)*(markedOutputMass u a.2/m)))^2 ≤
    ∑ z, (v z)^2
  rw [ha]
  exact hc

#print axioms conditionalBins_affinity_sq_le
/-- The exact marked-bin decoder fidelity is at least the squared secrecy
bound for the classical law. This is a deterministic inequality. -/
theorem conditionalBins_fidelity_ge_secrecy (u : J → Z → ℝ) (hJ : 0 < Fintype.card J)
    (hu : ∀ j z, 0 ≤ u j z) (hn : ∀ j, ∑ z, u j z = 1) {δ : ℝ} (hδ : δ ≤ 1)
    (hTV : (∑ a : J × Z, |u a.1 a.2/(Fintype.card J : ℝ) -
        markedOutputMass u a.2/(Fintype.card J : ℝ)|) ≤ 2*δ) :
    (1-δ)^2 ≤ binDecoderFidelity u := by
  let m : ℝ := Fintype.card J
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hJ
  let P (a : J × Z) : ℝ := u a.1 a.2/m
  let Q (a : J × Z) : ℝ := markedOutputMass u a.2/m
  have hP : ∀ a, 0 ≤ P a := fun a => div_nonneg (hu a.1 a.2) hm.le
  have hQ : ∀ a, 0 ≤ Q a := fun a =>
    div_nonneg (div_nonneg (Finset.sum_nonneg (fun j _ => hu j a.2)) hm.le) hm.le
  have hP1 : ∑ a, P a = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [P,div_eq_mul_inv,← Finset.sum_mul,hn,one_mul,Finset.sum_const,
      nsmul_eq_mul,Finset.card_univ]
    exact mul_inv_cancel₀ hm.ne'
  have hQ1 : ∑ a, Q a = 1 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    have hs' (z : Z) : (∑ j : J, Q (j, z)) = markedOutputMass u z := by
      simp only [Q,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      change m * (markedOutputMass u z/m) = _
      field_simp
    simp_rw [hs']
    unfold markedOutputMass
    change (∑ z, (∑ j, u j z)/m) = _
    simp_rw [div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [hn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact mul_inv_cancel₀ hm.ne'
  have hA := classical_affinity_ge_one_sub_TV P Q hP hQ hP1 hQ1
  change (∑ a, |P a - Q a|) ≤ 2*δ at hTV
  have hb : 1-δ ≤ ∑ a, Real.sqrt (P a * Q a) := by linarith only [hA,hTV]
  have hs := (sq_le_sq₀ (sub_nonneg.mpr hδ)
    (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))).mpr hb
  exact hs.trans (conditionalBins_affinity_sq_le u hJ hu hn)

#print axioms conditionalBins_fidelity_ge_secrecy

end HeterogeneousPlatypus