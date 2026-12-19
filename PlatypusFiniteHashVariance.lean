module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace HeterogeneousPlatypus
open Finset

variable {X J S : Type*} [Fintype X] [Fintype J] [Fintype S] [DecidableEq X] [DecidableEq J]

/-- Deterministic pushforward of arbitrary finite real weights. -/
def pushHash (h : X → J) (w : X → ℝ) (j : J) : ℝ := ∑ x, if h x = j then w x else 0

omit [Fintype S] [DecidableEq X] in
theorem pushHash_sum (h : X → J) (w : X → ℝ) : ∑ j, pushHash h w j = ∑ x, w x := by
  unfold pushHash
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (h x)]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype S] [DecidableEq X] in
theorem pushHash_collision (h : X → J) (w : X → ℝ) :
    ∑ j, (pushHash h w j)^2 = ∑ x, ∑ y, if h x = h y then w x * w y else 0 := by
  unfold pushHash
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (h x)]
  · simp only [ite_true]
    by_cases hh : h x = h y
    · simp [hh]
    · simp [hh,Ne.symm hh]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [Fintype S] [DecidableEq X] in
theorem pushHash_center (h : X → J) (w : X → ℝ) (hJ : 0 < Fintype.card J) :
    ∑ j, (pushHash h w j - (∑ x, w x)/(Fintype.card J : ℝ))^2 =
      (∑ x, ∑ y, if h x = h y then w x*w y else 0) -
      (∑ x, w x)^2/(Fintype.card J : ℝ) := by
  let W := ∑ x, w x
  let m : ℝ := Fintype.card J
  have hm : m ≠ 0 := by dsimp [m]; exact_mod_cast hJ.ne'
  change (∑ j, (pushHash h w j - W/m)^2) = _ - W^2/m
  have hterm (j : J) : (pushHash h w j - W/m)^2 =
      (pushHash h w j)^2 - (2*(W/m))*pushHash h w j + (W/m)^2 := by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,pushHash_sum,pushHash_collision]
  simp only [Finset.sum_const, nsmul_eq_mul,Finset.card_univ]
  change _ - 2*(W/m)*W + m*(W/m)^2 = _ - W^2/m
  field_simp
  ring

/-- A finite collision bound. If a randomized hash has pair collision no more
than 1/M on distinct inputs, the expected squared deviation from the
uniform split is at most the squared input mass. No distributional
or quantum assumption is made here. -/
theorem weighted_hash_variance (h : S → X → J) (π : S → ℝ) (w : X → ℝ)
    (hp1 : ∑ s, π s = 1) (hw : ∀ x, 0 ≤ w x)
    (hJ : 0 < Fintype.card J)
    (hcoll : ∀ x y, x ≠ y → (∑ s, if h s x = h s y then π s else 0) ≤ 1/(Fintype.card J : ℝ)) :
    ∑ s, π s * (∑ j, (pushHash (h s) w j - (∑ x, w x)/(Fintype.card J : ℝ))^2) ≤
      ∑ x, (w x)^2 := by
  let m : ℝ := Fintype.card J
  let W := ∑ x, w x
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hJ
  have hA : (∑ s, π s * (∑ x, ∑ y, if h s x = h s y then w x*w y else 0)) =
      ∑ x, ∑ y, (∑ s, if h s x = h s y then π s else 0) * (w x*w y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hxy : h s x = h s y <;> simp [hxy]
  have hB (x y : X) : (∑ s, if h s x = h s y then π s else 0) * (w x*w y) ≤
      (if x = y then (w x)^2 else 0) + (w x*w y)/m := by
    by_cases hxy : x=y
    · subst y
      simp only [ite_true,hp1,one_mul]
      rw [← pow_two]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hm.le)
    · simp only [hxy,ite_false,zero_add]
      rw [← one_div_mul_eq_div]
      exact mul_le_mul_of_nonneg_right (hcoll x y hxy) (mul_nonneg (hw _) (hw _))
  have hc := Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset X)) fun y _ => hB x y
  have hdiag (x : X) : (∑ y, if x = y then (w x)^2 else 0) = (w x)^2 := by simp
  have hcross (x : X) : (∑ y, (w x*w y)/m) = (w x*W)/m := by
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum,W]
  have hc' : (∑ x, ∑ y, (∑ s, if h s x = h s y then π s else 0) * (w x*w y)) ≤
      (∑ x, (w x)^2) + W^2/m := by
    simp_rw [Finset.sum_add_distrib,hdiag,hcross] at hc
    rw [show (∑ x, w x * W / m) = W^2/m by
      simp only [div_eq_mul_inv,← Finset.sum_mul,W,pow_two]] at hc
    exact hc
  simp_rw [pushHash_center _ w hJ]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp1,one_mul,hA]
  change _ - W^2/m ≤ _
  linarith only [hc']

#print axioms pushHash_collision
#print axioms pushHash_center
#print axioms weighted_hash_variance
section L1
variable {Z : Type*} [Fintype Z]

/-- One-shot hashing error in L1, summed over all side information z. -/
theorem weighted_hash_L1 (h : S → X → J) (π : S → ℝ) (w : X → Z → ℝ)
    (hp : ∀ s, 0 ≤ π s) (hp1 : ∑ s, π s = 1) (hw : ∀ x z, 0 ≤ w x z)
    (hJ : 0 < Fintype.card J)
    (hcoll : ∀ x y, x ≠ y → (∑ s, if h s x = h s y then π s else 0) ≤ 1/(Fintype.card J : ℝ)) :
    (∑ s, π s * (∑ z, ∑ j, |pushHash (h s) (fun x => w x z) j -
      (∑ x, w x z)/(Fintype.card J : ℝ)|)) ≤
       ∑ z, Real.sqrt ((Fintype.card J : ℝ) * ∑ x, (w x z)^2) := by
  let m : ℝ := Fintype.card J
  have hm : 0 ≤ m := Nat.cast_nonneg _
  let v (s : S) (j : J) (z : Z) := pushHash (h s) (fun x => w x z) j - (∑ x, w x z)/m
  have hl (z : Z) :
       (∑ s, π s * (∑ j, |v s j z|)) ≤ Real.sqrt (m*(∑ x, (w x z)^2)) := by
    let a (u : S × J) := π u.1
    let b (u : S × J) := π u.1*(v u.1 u.2 z)^2
    let c (u : S × J) := π u.1*|v u.1 u.2 z|
    have hac (u : S × J) : (c u)^2 ≤ a u*b u := by
      dsimp [a,b,c]
      rw [mul_pow,sq_abs]
      ring_nf
      exact le_rfl
    have hs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (r := c) (f := a) (g := b) Finset.univ (fun u _ => hp u.1)
        (fun u _ => mul_nonneg (hp u.1) (sq_nonneg _)) (fun u _ => hac u)
    have ha : ∑ u : S × J, a u = m := by
      rw [Fintype.sum_prod_type]
      simp only [a,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,hp1,mul_one]
      rfl
    have hb : (∑ u : S × J, b u) ≤ ∑ x, (w x z)^2 := by
      rw [Fintype.sum_prod_type]
      simp only [b,← Finset.mul_sum]
      exact weighted_hash_variance h π (fun x => w x z) hp1 (fun x => hw x z) hJ hcoll
    have ht : (∑ s, π s * (∑ j, |v s j z|))^2 ≤ m*(∑ x, (w x z)^2) := by
      rw [ha,Fintype.sum_prod_type] at hs
      simp only [c,← Finset.mul_sum] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left hb hm)
    have hr : 0 ≤ m*(∑ x, (w x z)^2) := mul_nonneg hm (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun s _ => mul_nonneg (hp s)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hr]
    exact ht
  change (∑ s, π s * (∑ z, ∑ j, |v s j z|)) ≤ _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  simpa only [Finset.mul_sum] using hl z
end L1

#print axioms weighted_hash_L1

section ClassicalOverlap
variable {Ω : Type*} [Fintype Ω]

omit [Fintype X] [Fintype J] [Fintype S] [DecidableEq X] [DecidableEq J] in
theorem classical_affinity_ge_one_sub_TV (P Q : Ω → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hQ : ∀ i, 0 ≤ Q i)
    (hP1 : ∑ i, P i = 1) (hQ1 : ∑ i, Q i = 1) :
    1 - (∑ i, |P i - Q i|)/2 ≤ ∑ i, Real.sqrt (P i * Q i) := by
  have hl (i : Ω) : min (P i) (Q i) ≤ Real.sqrt (P i * Q i) := by
    have hs := Real.sq_sqrt (mul_nonneg (hP i) (hQ i))
    apply (sq_le_sq₀ (le_min (hP i) (hQ i)) (Real.sqrt_nonneg _)).mp
    rw [hs,pow_two]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hP i) (hQ i)) (hP i)
  have hm (i : Ω) : min (P i) (Q i) = (P i + Q i - |P i-Q i|)/2 := by
    by_cases h : P i ≤ Q i
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hh : Q i ≤ P i := (lt_of_not_ge h).le
      rw [min_eq_right hh,abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  have hg := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  simp only [hm,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,hP1,hQ1] at hg
  linarith only [hg]
end ClassicalOverlap

#print axioms classical_affinity_ge_one_sub_TV

end HeterogeneousPlatypus