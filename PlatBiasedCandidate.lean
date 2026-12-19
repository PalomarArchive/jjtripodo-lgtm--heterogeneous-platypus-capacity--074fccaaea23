module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PlatBiasedOptimizer
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace HeterogeneousPlatypus
open Finset Set

noncomputable def coherentScalar (p m : ℝ) : ℝ :=
  Real.binEntropy m+(1-m)*Real.binEntropy p-Real.binEntropy (p+(1-p)*m)

noncomputable def localReceiverMass (p m : ℝ) (j : Fin 3) : ℝ :=
  if j=0 then (1-m)*p else if j=1 then (1-m)*(1-p) else m

noncomputable def localEnvironmentMass (p m : ℝ) (j : Fin 2) : ℝ :=
  if j=0 then p+(1-p)*m else (1-p)*(1-m)

noncomputable def probabilityEntropy {κ : Type*} [Fintype κ] (q : κ → ℝ) : ℝ :=
  -∑ j, q j * Real.log (q j)

theorem local_mass_properties {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm0 : 0 < m) (hm1 : m < 1) :
    (∀ j, 0 < localReceiverMass p m j) ∧ (∀ j, 0 < localEnvironmentMass p m j) ∧
    (∑ j, localReceiverMass p m j) = 1 ∧ (∑ j, localEnvironmentMass p m j) = 1 := by
  have h1m := sub_pos.mpr hm1
  have h1p := sub_pos.mpr hp1
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [localReceiverMass] <;> positivity
  · intro j
    fin_cases j <;> simp [localEnvironmentMass] <;> positivity
  · simp [localReceiverMass, Fin.sum_univ_succ]; ring
  · simp [localEnvironmentMass, Fin.sum_univ_succ]; ring

theorem local_mass_entropy {p m : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (_hm0 : 0 < m) (hm1 : m < 1) :
    probabilityEntropy (localReceiverMass p m) - probabilityEntropy (localEnvironmentMass p m) =
      coherentScalar p m := by
  have h1m := sub_pos.mpr hm1
  have h1p := sub_pos.mpr hp1
  have hR : probabilityEntropy (localReceiverMass p m) =
      Real.binEntropy m+(1-m)*Real.binEntropy p := by
    have hrece : probabilityEntropy (localReceiverMass p m) =
        -((1-m)*p*Real.log ((1-m)*p)+(1-m)*(1-p)*Real.log ((1-m)*(1-p))+m*Real.log m) := by
      simp [probabilityEntropy, localReceiverMass, Fin.sum_univ_succ,add_assoc]
    rw [hrece, Real.log_mul h1m.ne' hp0.ne', Real.log_mul h1m.ne' h1p.ne',
      Real.binEntropy, Real.binEntropy]
    simp only [Real.log_inv]
    ring
  have hE : probabilityEntropy (localEnvironmentMass p m) = Real.binEntropy (p+(1-p)*m) := by
    simp [probabilityEntropy, localEnvironmentMass, Fin.sum_univ_two]
    rw [Real.binEntropy, Real.log_inv, Real.log_inv]
    rw [show 1-(p+(1-p)*m) = (1-p)*(1-m) by ring]
    ring
  rw [hR,hE,coherentScalar]

theorem scalar_optimum_entropy {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hpx : p < x) (hx1 : x < 1)
    (hstat : Real.exp (Real.binEntropy p)*beadPower p 1 x = x*(1-x)/(x-p)) :
    let m := (x-p)/(1-p)
    let C := x+Real.exp (Real.binEntropy p)*beadPower p 1 x
    0 < m ∧ m < 1 ∧ p+(1-p)*m=x ∧
      probabilityEntropy (localReceiverMass p m) - probabilityEntropy (localEnvironmentMass p m) =
        Real.log C := by
  dsimp only
  let m := (x-p)/(1-p)
  let d := Real.exp (Real.binEntropy p)
  let b := beadPower p 1 x
  let C := x+d*b
  have hx0 := hp0.trans hpx
  have h1x := sub_pos.mpr hx1
  have hxp := sub_pos.mpr hpx
  have h1p := sub_pos.mpr hp1
  have hm0 : 0 < m := div_pos hxp h1p
  have hm1 : m < 1 := (div_lt_iff₀ h1p).mpr (by linarith)
  have h1m := sub_pos.mpr hm1
  have hb0 : 0 < b := by unfold b; rw [beadPower_eq_exp hx0 h1x]; positivity
  have hd0 : 0 < d := Real.exp_pos _
  have hC0 : 0 < C := add_pos hx0 (mul_pos hd0 hb0)
  have hmX : p+(1-p)*m = x := by
    unfold m
    field_simp [h1p.ne']
    ring
  refine ⟨hm0,hm1,hmX,?_⟩
  rw [local_mass_entropy hp0 hp1 hm0 hm1, coherentScalar, hmX]
  change Real.binEntropy m + (1-m)*Real.binEntropy p-Real.binEntropy x = Real.log C
  have hmc : m*C = x := by
    unfold C
    change d*b = _ at hstat
    rw [hstat]
    unfold m
    field_simp [h1p.ne',hxp.ne']
    ring
  have h1mc : (1-m)*C = d*b := by
    have h : C = x+d*b := rfl
    linarith only [h,hmc]
  have hlogm : Real.log m = Real.log x - Real.log C := by
    rw [← hmc, Real.log_mul hm0.ne' hC0.ne']; ring
  have hlog1m : Real.log (1-m) = Real.log d+Real.log b - Real.log C := by
    rw [← Real.log_mul hd0.ne' hb0.ne', ← h1mc, Real.log_mul h1m.ne' hC0.ne']; ring
  have hb_log : Real.log b = logBead p x := by
    unfold b
    rw [beadPower_eq_exp hx0 h1x, one_mul, Real.log_exp]
  have hxE : -Real.binEntropy x = m*Real.log x+(1-m)*Real.log b := by
    rw [hb_log, Real.binEntropy,Real.log_inv,Real.log_inv]
    unfold logBead
    have hk : (1-m)*(1-p) = 1-x := by linarith only [hmX]
    linear_combination (Real.log (1-x)-Real.log x)*hmX
  have hd_log : Real.log d = Real.binEntropy p := Real.log_exp _
  rw [← hd_log, sub_eq_add_neg, hxE, Real.binEntropy, Real.log_inv, Real.log_inv, hlogm,hlog1m]
  ring

#print axioms local_mass_properties
#print axioms local_mass_entropy
#print axioms scalar_optimum_entropy

/- The weighted product-sum argument generalizes the pinned symmetric
   PlatypusProductEntropy proof to a different output distribution per site. -/
section Product

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

noncomputable def heterogeneousMass (q : ι → κ → ℝ) (v : ι → κ) : ℝ :=
  ∏ i, q i (v i)

theorem heterogeneousMass_normalizes (q : ι → κ → ℝ) (hq : ∀ i, ∑ j, q i j = 1) :
    ∑ v : ι → κ, heterogeneousMass q v = 1 := by
  classical
  unfold heterogeneousMass
  rw [← Fintype.prod_sum]
  simp [hq]

theorem heterogeneousMass_coordinate_summation
    (q : ι → κ → ℝ) (g : κ → ℝ) (hq : ∀ i, ∑ j, q i j = 1) (i : ι) :
    (∑ v : ι → κ, heterogeneousMass q v * g (v i)) = ∑ j, q i j * g j := by
  classical
  let Q (k : ι) (v : κ) := if k=i then q k v*g v else q k v
  have hh (v : ι → κ) : heterogeneousMass q v * g (v i) = ∏ k, Q k (v k) := by
    unfold heterogeneousMass Q
    simp_rw [show ∀ (k : ι), (if k=i then q k (v k)*g (v k) else q k (v k)) =
        q k (v k) * (if k=i then g (v k) else 1) by
        intro k; split <;> simp_all]
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  simp_rw [hh]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [Q]
  · intro k _ hk
    simp [Q,hk,hq]
  · simp

theorem heterogeneousMass_entropy (q : ι → κ → ℝ)
    (hp : ∀ i j, 0 < q i j) (hq : ∀ i, ∑ j, q i j = 1) :
    probabilityEntropy (heterogeneousMass q) = ∑ i, probabilityEntropy (q i) := by
  classical
  unfold probabilityEntropy
  have hlog (v : ι → κ) : Real.log (heterogeneousMass q v) = ∑ i, Real.log (q i (v i)) := by
    unfold heterogeneousMass
    exact Real.log_prod (fun i _ => (hp i (v i)).ne')
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    heterogeneousMass_coordinate_summation q (fun j => Real.log (q i j)) hq i)

end Product

noncomputable def localInputMass (m : ℝ) (j : Fin 3) : ℝ :=
  if j=0 then 1-m else if j=1 then m else 0

theorem localInputMass_valid {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    (∀ i, 0 ≤ localInputMass m i) ∧ (∑ i, localInputMass m i) = 1 := by
  constructor
  · intro i; fin_cases i <;> simp [localInputMass,hm0,sub_nonneg.mpr hm1]
  · simp [localInputMass,Fin.sum_univ_succ]

/-- Product-state candidate from any stationary scalar biases. This
contains no physical channel wiring: the two distributions are the
explicit diagonal receiver/environment spectra to be matched by it. -/
theorem heterogeneous_product_candidate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p x : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hx : ∀ i, x i ∈ Ioo (p i) 1)
    (hstat : ∀ i, Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i) =
      x i*(1-x i)/(x i-p i)) :
    let m := fun i => (x i-p i)/(1-p i)
    let C := fun i => x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)
    let qR := fun i => localReceiverMass (p i) (m i)
    let qE := fun i => localEnvironmentMass (p i) (m i)
    (∀ v, 0 ≤ heterogeneousMass (fun i => localInputMass (m i)) v) ∧
    (∑ v, heterogeneousMass (fun i => localInputMass (m i)) v) = 1 ∧
    probabilityEntropy (heterogeneousMass qR) - probabilityEntropy (heterogeneousMass qE) =
      ∑ i, Real.log (C i) := by
  dsimp only
  let m i := (x i-p i)/(1-p i)
  let C i := x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)
  let qR i := localReceiverMass (p i) (m i)
  let qE i := localEnvironmentMass (p i) (m i)
  have hsc i := scalar_optimum_entropy (hp0 i) (hp1 i) (hx i).1 (hx i).2 (hstat i)
  have him i := localInputMass_valid (hsc i).1.le (hsc i).2.1.le
  have ham i := local_mass_properties (hp0 i) (hp1 i) (hsc i).1 (hsc i).2.1
  refine ⟨fun v => Finset.prod_nonneg (fun i _ => (him i).1 (v i)),
    heterogeneousMass_normalizes _ (fun i => (him i).2), ?_⟩
  change probabilityEntropy (heterogeneousMass qR) - probabilityEntropy (heterogeneousMass qE) =
    ∑ i, Real.log (C i)
  rw [heterogeneousMass_entropy qR (fun i => (ham i).1) (fun i => (ham i).2.2.1),
    heterogeneousMass_entropy qE (fun i => (ham i).2.1) (fun i => (ham i).2.2.2),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (hsc i).2.2.2)

#print axioms heterogeneousMass_entropy
#print axioms heterogeneous_product_candidate
end HeterogeneousPlatypus
