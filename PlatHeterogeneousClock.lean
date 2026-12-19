module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HeterogeneousPlatypus
open Finset Set
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/- The marked-pair reindexing below is copied from the pinned symmetric
   release (PlatypusMarkedSite / PlatypusMarkedSums). The equations
   following it generalize symmetric site powers to different clocks. -/

def markInsert :
    {p : Finset ι × ι // p.2 ∉ p.1} ≃ {p : Finset ι × ι // p.2 ∈ p.1} where
  toFun p := ⟨(insert p.1.2 p.1.1, p.1.2), mem_insert_self _ _⟩
  invFun p := ⟨(p.1.1.erase p.1.2, p.1.2), notMem_erase _ _⟩
  left_inv p := by
    apply Subtype.ext
    change ((insert p.1.2 p.1.1).erase p.1.2, p.1.2) = p.1
    rw [erase_insert p.2]
  right_inv p := by
    apply Subtype.ext
    change (insert p.1.2 (p.1.1.erase p.1.2), p.1.2) = p.1
    rw [insert_erase p.2]

theorem sum_inside (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ S, f (S,i)) = ∑ p : {q : Finset ι × ι // q.2 ∈ q.1}, f p.1 := by
  have e : (Finset.univ : Finset {q : Finset ι × ι // q.2 ∈ q.1}) =
      (Finset.univ : Finset (Finset ι × ι)).subtype (fun q => q.2 ∈ q.1) := by ext; simp
  rw [e, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp

theorem sum_outside (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ (Finset.univ \ S), f (S,i)) =
      ∑ p : {q : Finset ι × ι // q.2 ∉ q.1}, f p.1 := by
  have e : (Finset.univ : Finset {q : Finset ι × ι // q.2 ∉ q.1}) =
      (Finset.univ : Finset (Finset ι × ι)).subtype (fun q => q.2 ∉ q.1) := by ext; simp
  rw [e, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp [Finset.sdiff_eq_filter, Finset.sum_filter]

theorem mark_sum (f : Finset ι × ι → ℝ) :
    (∑ S : Finset ι, ∑ i ∈ (Finset.univ \ S), f (S,i)) =
      ∑ S : Finset ι, ∑ i ∈ S, f (S.erase i,i) := by
  rw [sum_outside, sum_inside (fun p => f (p.1.erase p.2,p.2))]
  exact Fintype.sum_equiv markInsert _ _ (fun p => by
    change f p.1 = f ((insert p.1.2 p.1.1).erase p.1.2,p.1.2)
    rw [Finset.erase_insert p.2])

noncomputable def clockWeight (w : ι → ℝ → ℝ) (S : Finset ι) (t : ℝ) : ℝ :=
  ∏ i ∈ Finset.univ \ S, w i t

noncomputable def clockPartition (w : ι → ℝ → ℝ) (T : Finset ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ S, clockWeight w S t * T S t

theorem clockWeight_erase (w : ι → ℝ → ℝ) (t : ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    clockWeight w (S.erase i) t = w i t * clockWeight w S t := by
  unfold clockWeight
  rw [sdiff_erase (mem_univ i), prod_insert (by simp [hi])]

theorem clockPartition_derivative
    {w : ι → ℝ → ℝ} {T : Finset ι → ℝ → ℝ} {t : ℝ} (dw : ι → ℝ)
    (hw : ∀ i, HasDerivAt (w i) (dw i) t) (E : Finset ι → ℝ)
    (hT : ∀ S, HasDerivAt (T S) (-T S t * E S) t) :
    HasDerivAt (clockPartition w T)
      (∑ S, clockWeight w S t * (-T S t * E S + ∑ i ∈ S, dw i * T (S.erase i) t)) t := by
  have hW (S : Finset ι) : HasDerivAt (clockWeight w S)
      (∑ i ∈ Finset.univ \ S, (∏ j ∈ (Finset.univ \ S).erase i, w j t) * dw i) t := by
    have hh := HasDerivAt.fun_finsetProd (u := Finset.univ \ S) (fun i _ => hw i)
    convert hh using 1
    · rfl
  have hf := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset ι)))
    (fun S _ => (hW S).mul (hT S))
  convert hf using 1
  · rfl
  · simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [add_comm (∑ S : Finset ι, clockWeight w S t * (-T S t * E S))]
    congr 1
    rw [show (∑ S : Finset ι,
      (∑ i ∈ Finset.univ \ S, (∏ j ∈ (Finset.univ \ S).erase i, w j t) * dw i) * T S t) =
      ∑ S : Finset ι, ∑ i ∈ Finset.univ \ S, (∏ j ∈ (Finset.univ \ S).erase i, w j t) * dw i * T S t by
      simp only [Finset.sum_mul]]
    rw [mark_sum (fun p => (∏ j ∈ (Finset.univ \ p.1).erase p.2, w j t) * dw p.2 * T p.1 t)]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro i hi
    rw [sdiff_erase (mem_univ i), erase_insert (by simp [hi])]
    unfold clockWeight
    ring

theorem clock_normalizer_derivative
    {φ : ι → ℝ → ℝ} {c : ι → ℝ} {t : ℝ}
    (hd : ∀ i, HasDerivAt (φ i) (c i * φ i t) t) :
    HasDerivAt (fun t => ∏ i, φ i t) ((∑ i, c i) * (∏ i, φ i t)) t := by
  have h := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι)) (fun i _ => hd i)
  convert h using 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_eq_mul, ← prod_erase_mul _ _ hi]
  ring

#print axioms clockPartition_derivative
#print axioms clock_normalizer_derivative

theorem clockPartition_subtract
    (w : ι → ℝ → ℝ) (T : Finset ι → ℝ → ℝ) (t : ℝ) (c : ι → ℝ) :
    (∑ i, c i) * clockPartition w T t =
      ∑ S, clockWeight w S t * (T S t * (∑ i ∈ S, c i)
        + ∑ i ∈ S, c i * w i t * T (S.erase i) t) := by
  unfold clockPartition
  rw [Finset.mul_sum]
  have hs : (∑ S : Finset ι, (∑ i, c i) * (clockWeight w S t * T S t)) =
      (∑ S : Finset ι, clockWeight w S t * (T S t * (∑ i ∈ S, c i))) +
      ∑ S : Finset ι, ∑ i ∈ Finset.univ \ S, c i * clockWeight w S t * T S t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    simp only [mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_sdiff (Finset.subset_univ S) (f := c)]
    ring
  rw [hs, mark_sum (fun z => c z.2 * clockWeight w z.1 t * T z.1 t), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_add]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change c i * clockWeight w (S.erase i) t * T (S.erase i) t = _
  rw [clockWeight_erase w t hi]
  ring

theorem clockPartition_bound
    {w : ι → ℝ → ℝ} {T : Finset ι → ℝ → ℝ} {t : ℝ}
    (dw c : ι → ℝ) (E : Finset ι → ℝ) (P cost : Finset ι → ι → ℝ)
    (hw : ∀ i, 0 ≤ w i t) (hT : ∀ S, 0 ≤ T S t)
    (hpair : ∀ S i, i ∈ S → T (S.erase i) t = T S t * P S i)
    (hE : ∀ S, (∑ i ∈ S, cost S i) ≤ E S)
    (hslope : ∀ S i, i ∈ S → (dw i - c i*w i t)*P S i - cost S i ≤ c i) :
    (∑ S, clockWeight w S t * (-T S t * E S + ∑ i ∈ S, dw i * T (S.erase i) t))
      ≤ (∑ i, c i) * clockPartition w T t := by
  rw [clockPartition_subtract]
  apply Finset.sum_le_sum
  intro S _
  have hW : 0 ≤ clockWeight w S t := Finset.prod_nonneg (fun i _ => hw i)
  apply mul_le_mul_of_nonneg_left _ hW
  have hb := Finset.sum_le_sum (fun i hi => hslope S i hi)
  simp only [sub_mul, Finset.sum_sub_distrib] at hb
  have he := hE S
  have hu : (∑ i ∈ S, dw i * P S i) - E S ≤ (∑ i ∈ S, c i) +
      (∑ i ∈ S, c i * w i t * P S i) := by linarith only [hb, he]
  have hm := mul_le_mul_of_nonneg_left hu (hT S)
  rw [mul_sub, mul_add] at hm
  have hleft :
      (∑ i ∈ S, dw i * T (S.erase i) t) =
        ∑ i ∈ S, T S t * (dw i * P S i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair S i hi]
    ring
  have hright :
      (∑ i ∈ S, c i * w i t * T (S.erase i) t) =
        ∑ i ∈ S, T S t * (c i * w i t * P S i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpair S i hi]
    ring
  rw [hleft, hright]
  simp_rw [← Finset.mul_sum]
  linarith only [hm]

#print axioms clockPartition_subtract
#print axioms clockPartition_bound

/-- Every site may use its own clock, normalizer, and scalar entropy
cost. No divisions by a site weight are required. -/
theorem clockPartition_antitone
    (w φ dw c : ι → ℝ → ℝ) (T E : Finset ι → ℝ → ℝ)
    (P cost : Finset ι → ι → ℝ → ℝ)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (w i) (dw i t) t)
    (hw0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 ≤ w i t)
    (hφ : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, HasDerivAt (φ i) (c i t * φ i t) t)
    (hφ0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ i, 0 < φ i t)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hT0 : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * P S i t)
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, cost S i t) ≤ E S t)
    (hslope : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S →
      (dw i t - c i t*w i t)*P S i t - cost S i t ≤ c i t) :
    AntitoneOn (fun t => clockPartition w T t / (∏ i, φ i t)) (Ioo (0:ℝ) 1) := by
  let F := clockPartition w T
  let B (t : ℝ) := ∏ i, φ i t
  let dF (t : ℝ) := ∑ S, clockWeight w S t * (-T S t * E S t +
    ∑ i ∈ S, dw i t * T (S.erase i) t)
  let C (t : ℝ) := ∑ i, c i t
  have hB0 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : 0 < B t :=
    Finset.prod_pos (fun i _ => hφ0 t ht i)
  have hquot {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun t => F t / B t) ((dF t * B t - F t * (C t*B t)) / B t^2) t := by
    exact (clockPartition_derivative (fun i => dw i t) (hw t ht)
      (fun S => E S t) (hT t ht)).div (clock_normalizer_derivative (hφ t ht)) (hB0 ht).ne'
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro t ht
    exact (hquot ht).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro t ht
    exact (hquot ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro t ht
    rw [(hquot ht).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hb : dF t ≤ C t * F t :=
      clockPartition_bound (fun i => dw i t) (fun i => c i t) (fun S => E S t)
        (fun S i => P S i t) (fun S i => cost S i t)
        (hw0 t ht) (hT0 t ht) (hpair t ht) (hE t ht) (hslope t ht)
    have hm := mul_le_mul_of_nonneg_right hb (hB0 ht).le
    nlinarith only [hm]

#print axioms clockPartition_antitone
end HeterogeneousPlatypus
