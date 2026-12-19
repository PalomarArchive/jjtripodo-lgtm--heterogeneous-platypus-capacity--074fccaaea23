module
public import PlatypusPartitionDifferential

@[expose] public section
namespace PlatypusPartitionMonotone
open Set Finset PlatypusMarkedSums PlatypusPartitionDifferential PlatypusEntropyShape
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem partition_antitone_on
    (w D : ℝ → ℝ) (T : Finset ι → ℝ → ℝ)
    (dw c r : ℝ → ℝ) (E : Finset ι → ℝ → ℝ) (G : Finset ι → ι → ℝ → ℝ)
    (hw : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt w (dw t) t)
    (hD : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt D (c t * D t) t)
    (hDp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < D t)
    (hwt : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ w t)
    (hT : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, HasDerivAt (T S) (-T S t * E S t) t)
    (hpos : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, 0 ≤ T S t)
    (hpair : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S → T (S.erase i) t = T S t * (G S i t)^(r t))
    (hE : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S, (∑ i ∈ S, cost (G S i t)) ≤ E S t)
    (hcost : ∀ t ∈ Ioo (0:ℝ) 1, ∀ S i, i ∈ S →
      (dw t-c t*w t)*(G S i t)^(r t) - cost (G S i t) ≤ c t) :
    AntitoneOn (fun t => partition w T t / D t ^ Fintype.card ι) (Ioo (0:ℝ) 1) := by
  let n := Fintype.card ι
  let F := partition w T
  let p (t : ℝ) := ∑ S, w t ^ miss S * (-(T S t * E S t) + dw t * ∑ i ∈ S, T (S.erase i) t)
  have hF (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt F (p t) t :=
    partition_derivative (hw t ht) (fun S => E S t) (hT t ht)
  have hDp' (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt (fun x => D x ^ n)
      ((n : ℝ) * c t * D t ^ n) t := by
    have hd := (hD t ht).pow n
    change HasDerivAt (fun x => D x ^ n) _ t at hd
    convert hd using 1
    cases n with
    | zero => simp
    | succ k => simp only [Nat.succ_sub_one, pow_succ' (D t) k]; ring
  have hdiff (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :=
    (hF t ht).div (hDp' t ht) (pow_ne_zero _ (hDp t ht).ne')
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      deriv (fun t => F t / D t ^ n) t ≤ 0 := by
    have h := hdiff t ht
    change HasDerivAt (fun t => F t / D t ^ n) _ t at h
    rw [h.deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hb : p t ≤ (n : ℝ)*c t*F t := partition_subtract_bound (hwt t ht)
      (hpos t ht) (fun S => E S t) (fun S i => G S i t) (hpair t ht) (hE t ht) (hcost t ht)
    have hm := mul_le_mul_of_nonneg_right hb (pow_nonneg (hDp t ht).le n)
    nlinarith only [hm]
  change AntitoneOn (fun t => F t / D t ^ n) _
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
  · intro t ht
    exact (hdiff t ht).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro t ht
    exact (hdiff t ht).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    exact hder

#print axioms partition_antitone_on
end PlatypusPartitionMonotone
