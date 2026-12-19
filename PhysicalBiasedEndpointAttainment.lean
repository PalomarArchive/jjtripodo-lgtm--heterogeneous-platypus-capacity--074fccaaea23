module

public import PhysicalBiasedCoherentMaximum

@[expose] public section

/-! Product attainment through both strict-interior and noiseless sites.
Zero output probabilities are handled exactly, with the same trace
entropy convention as the native channel. This is a lower-attainment
statement; the boundary converse comes from a separate argument. -/

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel PlatypusProductEntropy
open PlatypusTraceExpVariational
open scoped ComplexOrder

section Product
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Heterogeneous entropy additivity for nonnegative normalized weights.
If a word has zero weight, both of its contributions vanish without
pretending that the logarithm of the product is the sum of logarithms. -/
theorem heterogeneousMass_entropy_nonnegative (q : ι → κ → ℝ)
    (hp : ∀ i j, 0 ≤ q i j) (hq : ∀ i, ∑ j, q i j = 1) :
    probabilityEntropy (heterogeneousMass q) = ∑ i, probabilityEntropy (q i) := by
  classical
  unfold probabilityEntropy
  have hlog (v : ι → κ) : heterogeneousMass q v * Real.log (heterogeneousMass q v) =
      ∑ i, heterogeneousMass q v * Real.log (q i (v i)) := by
    by_cases H : ∀ i, 0 < q i (v i)
    · have hh : Real.log (heterogeneousMass q v) = ∑ i, Real.log (q i (v i)) :=
        Real.log_prod (fun i _ => (H i).ne')
      rw [hh,Finset.mul_sum]
    · push Not at H
      obtain ⟨k,hk⟩ := H
      have hz : heterogeneousMass q v = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (le_antisymm hk (hp k (v k)))
      simp [hz]
  simp_rw [hlog]
  rw [Finset.sum_comm,Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ =>
    heterogeneousMass_coordinate_summation q (fun j => Real.log (q i j)) hq i)

end Product

theorem local_mass_properties_closed {p m : ℝ} (hp : p ∈ Set.Icc 0 1) (hm : m ∈ Set.Icc 0 1) :
    (∀ j, 0 ≤ localReceiverMass p m j) ∧ (∀ j, 0 ≤ localEnvironmentMass p m j) ∧
    (∑ j, localReceiverMass p m j) = 1 ∧ (∑ j, localEnvironmentMass p m j) = 1 := by
  have h1m := sub_nonneg.mpr hm.2
  have hm0 := hm.1
  have hp0 := hp.1
  have h1p := sub_nonneg.mpr hp.2
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [localReceiverMass] <;> positivity
  · intro j
    fin_cases j <;> simp [localEnvironmentMass] <;> positivity
  · simp [localReceiverMass,Fin.sum_univ_succ]; ring
  · simp [localEnvironmentMass,Fin.sum_univ_succ]; ring

theorem local_noiseless_attainment :
    probabilityEntropy (localReceiverMass 1 (1/2)) -
      probabilityEntropy (localEnvironmentMass 1 (1/2)) = Real.log (scalarCapacityValue 1) := by
  rw [scalarCapacityValue_at_one]
  norm_num [probabilityEntropy,localReceiverMass,localEnvironmentMass,Fin.sum_univ_succ]
  rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0), Real.log_one]
  ring

theorem scalar_site_attainment_closed {p : ℝ} (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    ∃ m ∈ Set.Icc (0:ℝ) 1, probabilityEntropy (localReceiverMass p m) -
      probabilityEntropy (localEnvironmentMass p m) = Real.log (scalarCapacityValue p) := by
  rcases eq_or_lt_of_le hp.2 with H | H
  · subst p
    exact ⟨1/2,⟨by norm_num,by norm_num⟩,local_noiseless_attainment⟩
  · obtain ⟨x,hx,hC,hstat⟩ := scalarCapacityValue_attained_interior hp.1 H
    have h := scalar_optimum_entropy (by linarith [hp.1]) H hx.1 hx.2 hstat
    refine ⟨(x-p)/(1-p),⟨h.1.le,h.2.1.le⟩,?_⟩
    exact h.2.2.2.trans (congrArg Real.log hC).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An actual physical density attains the claimed finite-block value
for every list of biases in [1/2,1], including any mix of noiseless and
strict-interior sites. -/
theorem closed_weighted_physical_product_attainment
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    (∑ i, Real.log (scalarCapacityValue (p i))) ∈
      Set.range (biasedCoherentNatsOnDensity p) := by
  have hh (i : ι) := scalar_site_attainment_closed (hp i)
  choose m hm hval using hh
  have hp' : ∀ i, p i ∈ Set.Icc (0:ℝ) 1 := fun i =>
    ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans (hp i).1,(hp i).2⟩
  let ρ : BiasedDensity ι := ⟨physicalCandidateHet m, physicalCandidateHet_psd m hm,
    physicalCandidateHet_trace m hm⟩
  refine ⟨ρ,?_⟩
  unfold biasedCoherentNatsOnDensity biasedCoherentNats
  rw [PlatypusOneSiteBudget.entropy_congr (receiver_psdHet p ρ.2.1).isHermitian (rd_herm _)
      (receiver_physicalCandidateHet p m hp'),
    PlatypusOneSiteBudget.entropy_congr (environment_psdHet p ρ.2.1).isHermitian (rd_herm _)
      (environment_physicalCandidateHet p m hp'),
    diagonal_entropy,diagonal_entropy]
  change probabilityEntropy (heterogeneousMass (fun i => localReceiverMass (p i) (m i))) -
    probabilityEntropy (heterogeneousMass (fun i => localEnvironmentMass (p i) (m i))) = _
  have G (i : ι) := local_mass_properties_closed (hp' i) (hm i)
  rw [heterogeneousMass_entropy_nonnegative _ (fun i => (G i).1) (fun i => (G i).2.2.1),
    heterogeneousMass_entropy_nonnegative _ (fun i => (G i).2.1) (fun i => (G i).2.2.2),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => hval i)

#print axioms heterogeneousMass_entropy_nonnegative
#print axioms local_noiseless_attainment
#print axioms closed_weighted_physical_product_attainment
end HeterogeneousPlatypus
