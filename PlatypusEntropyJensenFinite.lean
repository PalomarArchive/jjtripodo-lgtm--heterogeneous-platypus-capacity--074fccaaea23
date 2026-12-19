module
public import PlatypusEntropyShape
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section
namespace PlatypusEntropyJensen
open Set
open scoped BigOperators
open PlatypusEntropyShape

noncomputable def posteriorOverlap (p : ℝ) : ℝ := Real.sqrt (p * (1-p))

theorem overlap_mem {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    posteriorOverlap p ∈ Icc (0:ℝ) (1/2) := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hs := Real.sq_sqrt hv
  have hn := Real.sqrt_nonneg (p*(1-p))
  refine ⟨hn, ?_⟩
  unfold posteriorOverlap
  nlinarith [sq_nonneg (p - 1/2)]

theorem cost_overlap {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    cost (posteriorOverlap p) = Real.binEntropy p := by
  have hv : 0 ≤ p*(1-p) := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  unfold cost rad posteriorOverlap
  rw [Real.sq_sqrt hv, show 1-4*(p*(1-p))=(1-2*p)^2 by ring, Real.sqrt_sq_eq_abs]
  by_cases h : p ≤ 1/2
  · rw [abs_of_nonneg (by linarith : 0 ≤ (1:ℝ)-2*p)]
    congr 1
    ring
  · rw [abs_of_neg (by linarith : (1:ℝ)-2*p < 0),
      show (1 -( -(1-2*p)))/2 = 1-p by ring, Real.binEntropy_one_sub]

/-- Classical posterior Jensen for a finite ensemble, with exact binary entropy. -/
theorem posterior_finset_jensen {ι : Type*} (t : Finset ι) (w p : ι → ℝ)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ Icc (0:ℝ) 1) :
    cost (∑ i ∈ t, w i * posteriorOverlap (p i)) ≤ ∑ i ∈ t, w i * Real.binEntropy (p i) := by
  have h := cost_convex.map_sum_le hw0 hw1 (fun i hi => overlap_mem (hp i hi))
  simp only [smul_eq_mul] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => ?_)
  rw [cost_overlap (hp i hi)]

#print axioms cost_overlap
#print axioms posterior_finset_jensen
end PlatypusEntropyJensen
