module
public import PlatypusMarkedSums
public import PlatypusThermalSite

@[expose] public section
namespace PlatypusPartitionDifferential
open Finset PlatypusMarkedSums PlatypusEntropyShape
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def partition (w : ℝ → ℝ) (T : Finset ι → ℝ → ℝ) (t : ℝ) :=
  ∑ S, w t ^ miss S * T S t

theorem partition_derivative
    {w : ℝ → ℝ} {T : Finset ι → ℝ → ℝ} {t dw : ℝ}
    (hw : HasDerivAt w dw t) (E : Finset ι → ℝ)
    (hT : ∀ S, HasDerivAt (T S) (-T S t * E S) t) :
    HasDerivAt (partition w T)
      (∑ S, w t ^ miss S * (-(T S t * E S) + dw * ∑ i ∈ S, T (S.erase i) t)) t := by
  have hterm (S : Finset ι) :
      HasDerivAt (fun t => w t ^ miss S * T S t)
        (((miss S : ℝ) * w t ^ (miss S - 1) * dw) * T S t +
          w t ^ miss S * (-T S t * E S)) t := (hw.pow (miss S)).mul (hT S)
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Finset ι)))
    (fun S _ => hterm S)
  change HasDerivAt (partition w T) _ t at h
  convert h using 1
  have ht (S : Finset ι) :
      ((miss S : ℝ) * w t ^ (miss S - 1) * dw) * T S t =
        dw * ((miss S : ℝ) * w t ^ (miss S - 1) * T S t) := by ring
  simp only [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [marked_weight]
  simp only [Finset.mul_sum]
  have he : (∑ S : Finset ι, ∑ i ∈ S, w t ^ miss S * (dw * T (S.erase i) t)) =
      ∑ S : Finset ι, ∑ i ∈ S, dw * (w t ^ miss S * T (S.erase i) t) := by
    simp only [mul_left_comm]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [he]
  simp [add_comm]

theorem partition_subtract_bound
    {w : ℝ → ℝ} {T : Finset ι → ℝ → ℝ} {t dw c r : ℝ}
    (hwt : 0 ≤ w t) (hpos : ∀ S, 0 ≤ T S t)
    (E : Finset ι → ℝ) (G : Finset ι → ι → ℝ)
    (hpair : ∀ S i, i ∈ S → T (S.erase i) t = T S t * (G S i)^r)
    (hE : ∀ S, (∑ i ∈ S, cost (G S i)) ≤ E S)
    (hcost : ∀ S i, i ∈ S → (dw-c*w t)*(G S i)^r - cost (G S i) ≤ c) :
    (∑ S, w t ^ miss S * (-(T S t * E S) + dw * ∑ i ∈ S, T (S.erase i) t))
        ≤ (Fintype.card ι : ℝ) * c * partition w T t := by
  unfold partition
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc ((Fintype.card ι : ℝ)*c)]
  rw [marked_split]
  apply Finset.sum_le_sum
  intro S _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hwt _)
  have hp : (∑ i ∈ S, T (S.erase i) t) = T S t * ∑ i ∈ S, (G S i)^r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (hpair S)
  rw [hp]
  have h := Finset.sum_le_sum (fun i hi => hcost S i hi)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at h
  have hk := sub_le_sub_left (hE S) ((dw-c*w t)*(∑ i ∈ S, (G S i)^r))
  have hl : (dw-c*w t)*(∑ i ∈ S, (G S i)^r) - E S ≤ (S.card : ℝ)*c := hk.trans h
  have hm := mul_le_mul_of_nonneg_left hl (hpos S)
  nlinarith only [hm]

#print axioms partition_derivative
#print axioms partition_subtract_bound
end PlatypusPartitionDifferential
