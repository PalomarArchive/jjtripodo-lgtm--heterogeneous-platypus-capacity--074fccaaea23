module
public import PlatypusClockDifferential

@[expose] public section
namespace PlatypusSectorInterpolation
open Matrix Finset Set
open PlatypusSectorAverage PlatypusSectorErase PlatypusSectorBudget PlatypusSectorThermal
open PlatypusClockDifferential PlatypusPartitionDifferential PlatypusPartitionMonotone
open PlatypusConcreteBudget PlatypusEntropyShape PlatypusGibbsDensity
open PlatypusTraceExpVariational PlatypusThermalWeight PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [DecidableEq ι]

noncomputable def stepGeom {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (i : ι) (r : ℝ) :=
  if hi : i ∈ S then sectorGeom hH S r ⟨i,hi⟩ else 0

theorem stepGeom_domain {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (i : ι) (r : ℝ) :
    stepGeom hH S i r ∈ Icc (0:ℝ) (1/2) := by
  unfold stepGeom
  split
  · rename_i hi
    change PlatypusOneSiteBudget.siteGeom ((sectorGibbs_pd hH S r).submatrix
        (packErase hi).injective).isHermitian ∈ Set.Icc _ _
    apply siteGeom_domain ((sectorGibbs_pd hH S r).submatrix (packErase hi).injective)
    rw [trace_reindex]
    exact gibbs_trace _
  · norm_num

theorem stepGeom_budget [Fintype ι] {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) :
    (∑ i ∈ S, cost (stepGeom hH S i r)) ≤ matEntropy (sectorGibbs_pd hH S r).isHermitian := by
  have hs : (Finset.univ : Finset {i // i ∈ S}) =
      (Finset.univ : Finset ι).subtype (fun i => i ∈ S) := by ext; simp
  have h := sector_budget hH S r
  have hh : (∑ i : {i // i ∈ S}, cost (sectorGeom hH S r i)) =
      ∑ i : {i // i ∈ S}, cost (stepGeom hH S i.1 r) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold stepGeom
    rw [dite_eq_left i.2]
  rw [hh, hs, Finset.sum_subtype_eq_sum_filter (fun i => cost (stepGeom hH S i r)),Finset.filter_mem_eq_inter,Finset.univ_inter] at h
  exact h

theorem actual_partition_antitone [Fintype ι]
    {H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ}
    (hH : H.IsHermitian) {a : ℝ} (ha : 0 < a) :
    AntitoneOn (fun t => partition (W a) (fun S t => sectorWeight hH S (1-t)) t /
      D a t ^ Fintype.card ι) (Ioo (0:ℝ) 1) := by
  apply partition_antitone_on (W a) (D a) (fun S t => sectorWeight hH S (1-t))
    (dW a) (C a) (fun t => 1-t)
    (fun S t => matEntropy (sectorGibbs_pd hH S (1-t)).isHermitian)
    (fun S i t => stepGeom hH S i (1-t))
  · exact fun t ht => W_derivative ha ht.2
  · exact fun t ht => D_derivative ha ht.2
  · exact fun t ht => D_pos ha ht.2
  · exact fun _ ht => W_nonneg ha ht
  · exact fun _ ht S => sector_time_derivative hH S ht.2
  · exact fun t _ S => (thermalWeight_pos (sectorAverage_herm hH) (1-t)).le
  · intro t _ S i hi
    unfold stepGeom
    rw [dite_eq_left hi]
    exact weight_pair hH (Finset.subset_univ S) ⟨i,hi⟩ (1-t)
  · exact fun t _ S => stepGeom_budget hH S (1-t)
  · exact fun t ht S i _ => clock_tangent ha ht (stepGeom_domain hH S i (1-t))

#print axioms actual_partition_antitone
end PlatypusSectorInterpolation
