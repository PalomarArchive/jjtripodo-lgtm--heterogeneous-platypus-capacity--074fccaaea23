module

public import PhysicalBiasedCoherentMaximum
public import PhysicalBiasedFlip

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix PlatypusChannel
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def densityReindexHet (e : (ι → A) ≃ (ι → A)) (ρ : BiasedDensity ι) :
    BiasedDensity ι := by
  refine ⟨ρ.1.submatrix e e, ρ.2.1.submatrix e, ?_⟩
  change ∑ i, ρ.1 (e i) (e i) = 1
  rw [e.bijective.sum_comp (fun i => ρ.1 i i)]
  exact ρ.2.2

theorem coherentNatsOnDensity_range_flipHet (p : ι → ℝ) (mask : ι → Bool) :
    Set.range (biasedCoherentNatsOnDensity (paramFlipHet p mask)) =
      Set.range (biasedCoherentNatsOnDensity p) := by
  let e := wordFlipHet inputFlipHet mask
  have lift (ρ : BiasedDensity ι) :
      biasedCoherentNatsOnDensity (paramFlipHet p mask) (densityReindexHet e.symm ρ) =
        biasedCoherentNatsOnDensity p ρ :=
    coherentNats_flipHet p mask ρ.2.1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨ρ, rfl⟩
    have h : densityReindexHet e.symm (densityReindexHet e ρ) = ρ := by
      apply Subtype.ext
      ext i j
      change ρ.1 (e (e.symm i)) (e (e.symm j)) = ρ.1 i j
      simp
    exact ⟨densityReindexHet e ρ, by rw [← lift, h]⟩
  · rintro _ ⟨ρ, rfl⟩
    exact ⟨densityReindexHet e.symm ρ, lift ρ⟩

theorem weighted_physical_coherent_nats_maximum_all_interior (p : ι → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) :
    IsGreatest (Set.range (biasedCoherentNatsOnDensity p))
      (∑ i, Real.log (scalarCapacityValue (normalizeBiasHet p i))) := by
  have h := weighted_physical_coherent_nats_maximum
    (normalizeBiasHet p) (normalizeBiasHet_range p hp0 hp1)
  change IsGreatest (Set.range (biasedCoherentNatsOnDensity
    (paramFlipHet p (fun i => decide (p i < 1/2))))) _ at h
  rwa [coherentNatsOnDensity_range_flipHet] at h

#print axioms coherentNatsOnDensity_range_flipHet
#print axioms weighted_physical_coherent_nats_maximum_all_interior

end HeterogeneousPlatypus
