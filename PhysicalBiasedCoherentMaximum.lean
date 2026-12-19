module

public import PhysicalBiasedProductAttainment
public import PhysicalBiasedCoherentUpper
public import PlatBiasedEndpoint

@[expose] public section

/-!
For the original (single-parameter) biased platypus family, this file
checks the heterogeneous finite-block coherent-information value and the
homogeneous regularized coherent-information value. It does not check
the operational quantum coding theorem that identifies the latter with
the unassisted quantum capacity.
-/

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def BiasedDensity (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  {ρ : Matrix (ι → A) (ι → A) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

noncomputable def biasedCoherentNatsOnDensity (p : ι → ℝ) (ρ : BiasedDensity ι) : ℝ :=
  biasedCoherentNats p ρ.2.1

noncomputable def biasedCoherentBitsOnDensity (p : ι → ℝ) (ρ : BiasedDensity ι) : ℝ :=
  biasedCoherentNatsOnDensity p ρ / Real.log 2

/-- Actual tensor-product channel with an independent strict-interior
bias at each site: maximization, not merely existence of a test input. -/
theorem weighted_physical_coherent_nats_maximum
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2:ℝ) 1) :
    IsGreatest (Set.range (biasedCoherentNatsOnDensity p)) (∑ i, Real.log (scalarCapacityValue (p i))) := by
  obtain ⟨x,hx,hstat,hpos,hopt⟩ := chosen_bias_optimizerHet p hp
  have hp0 : ∀ i, 0 < p i := fun i => (show (0:ℝ) < 1/2 by norm_num).trans_le (hp i).1
  have hp1 : ∀ i, p i < 1 := fun i => (hp i).2
  have hIx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1 :=
    fun i => ⟨((hp0 i).trans (hx i).1).le, (hx i).2.le⟩
  have hValues : ∀ i, scalarCapacityValue (p i) =
      x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i) := by
    intro i
    have hg : IsGreatest (biasedObjective (p i) '' Set.Icc (1/2:ℝ) 1)
        (biasedObjective (p i) (x i)) := by
      refine ⟨⟨x i,⟨(hp i).1.trans (hx i).1.le, (hx i).2.le⟩,rfl⟩,?_⟩
      intro a ha
      obtain ⟨u,hu,rfl⟩ := ha
      exact hopt i u ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans hu.1,hu.2⟩
    exact hg.csSup_eq
  have hsum : (∑ i, Real.log (scalarCapacityValue (p i))) =
      ∑ i, Real.log (x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) := by
    simp_rw [hValues]
  refine ⟨?_,?_⟩
  · obtain ⟨ρ,hρ,htr,he⟩ := weighted_physical_product_attainment p x hp0 hp1 hx hstat
    let ρ' : BiasedDensity ι := ⟨ρ,hρ,htr⟩
    refine ⟨ρ',?_⟩
    exact he.trans hsum.symm
  · rintro a ⟨ρ,rfl⟩
    have hu := coherentNats_upperHet p x hp hIx (fun i => (hpos i).le) hopt ρ.2.1 ρ.2.2
    change biasedCoherentNatsOnDensity p ρ ≤ _ at hu
    rw [Real.log_prod (fun i _ => (hpos i).ne'), ← hsum] at hu
    exact hu

theorem weighted_physical_coherent_bits_maximum
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2:ℝ) 1) :
    IsGreatest (Set.range (biasedCoherentBitsOnDensity p))
      ((∑ i, Real.log (scalarCapacityValue (p i)))/Real.log 2) := by
  let h := weighted_physical_coherent_nats_maximum p hp
  refine ⟨?_,?_⟩
  · obtain ⟨ρ,hρ⟩ := h.1
    exact ⟨ρ, congrArg (fun z => z / Real.log 2) hρ⟩
  · rintro a ⟨ρ,rfl⟩
    exact div_le_div_of_nonneg_right (h.2 (Set.mem_range_self ρ)) (Real.log_nonneg (by norm_num))

/-- Homogeneous per-block coherent-information supremum in bits. -/
noncomputable def homogeneousBiasedQ (p : ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (biasedCoherentBitsOnDensity (fun _ : Fin n => p)))

theorem homogeneous_biased_all_uses (p : ℝ) (hp : p ∈ Set.Ico (1/2:ℝ) 1) (n : ℕ) :
    homogeneousBiasedQ p n = (n:ℝ)*(Real.log (scalarCapacityValue p)/Real.log 2) := by
  have h := weighted_physical_coherent_bits_maximum (fun _ : Fin n => p) (fun _ => hp)
  simpa [homogeneousBiasedQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_assoc] using h.csSup_eq

/-- Homogeneous regularization over positive block lengths, mirroring the
public symmetric API. No operational coding data enter this definition. -/
noncomputable def homogeneousBiasedRegularizedBits (p : ℝ) : ℝ :=
  sSup (Set.range (fun n : ℕ => homogeneousBiasedQ p (n+1) / ((n:ℝ)+1)))

theorem homogeneous_biased_regularized_bits (p : ℝ) (hp : p ∈ Set.Ico (1/2:ℝ) 1) :
    homogeneousBiasedRegularizedBits p = Real.log (scalarCapacityValue p)/Real.log 2 := by
  have h (n : ℕ) : homogeneousBiasedQ p (n+1) / ((n:ℝ)+1) =
      Real.log (scalarCapacityValue p)/Real.log 2 := by
    rw [homogeneous_biased_all_uses p hp,Nat.cast_add,Nat.cast_one,mul_comm (((n:ℝ)+1))]
    exact mul_div_cancel_right₀ _ (by positivity)
  unfold homogeneousBiasedRegularizedBits
  refine IsGreatest.csSup_eq ⟨⟨0,h 0⟩,?_⟩
  rintro a ⟨n,rfl⟩
  exact (h n).le

#print axioms weighted_physical_coherent_nats_maximum
#print axioms weighted_physical_coherent_bits_maximum
#print axioms homogeneous_biased_all_uses
#print axioms homogeneous_biased_regularized_bits
end HeterogeneousPlatypus
