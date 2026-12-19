module

public import PhysicalBiasedChannel
public import PlatBiasedCandidate
public import PlatypusProductEntropy

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel PlatypusDiagonalFunctional PlatypusProductEntropy
open PlatypusTraceExpVariational
open scoped ComplexOrder

set_option maxHeartbeats 1200000

theorem local_receiver_candidateHet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (b b' : B) :
    (∑ i : A, receiverCoeffHet p b b' i i * (localInputMass m i : ℂ)) =
      if b=b' then (localReceiverMass p m b : ℂ) else 0 := by
  have h0 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have h1 : (Real.sqrt (1-p) : ℂ) * (Real.sqrt (1-p) : ℂ) = ((1-p : ℝ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  fin_cases b <;> fin_cases b' <;>
    norm_num [receiverCoeffHet,ampHet,localInputMass,localReceiverMass,Fin.sum_univ_succ,h0,h1] <;>
    ring

theorem local_environment_candidateHet {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℝ) (b b' : E) :
    (∑ i : A, environmentCoeffHet p b b' i i * (localInputMass m i : ℂ)) =
      if b=b' then (localEnvironmentMass p m b : ℂ) else 0 := by
  have h0 : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p:ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have h1 : (Real.sqrt (1-p) : ℂ) * (Real.sqrt (1-p) : ℂ) = ((1-p : ℝ):ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr hp1)
  fin_cases b <;> fin_cases b' <;>
    norm_num [environmentCoeffHet,ampHet,localInputMass,localEnvironmentMass,Fin.sum_univ_succ,h0,h1]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def physicalCandidateHet (m : ι → ℝ) : Matrix (ι → A) (ι → A) ℂ :=
  rd (heterogeneousMass (fun k => localInputMass (m k)))

omit [DecidableEq ι] in
theorem physicalCandidateHet_psd (m : ι → ℝ) (hm : ∀ i, m i ∈ Set.Icc 0 1) :
    (physicalCandidateHet m).PosSemidef := by
  unfold physicalCandidateHet rd
  apply Matrix.PosSemidef.diagonal
  intro u
  change (0:ℂ) ≤ (heterogeneousMass (fun k => localInputMass (m k)) u : ℂ)
  exact_mod_cast (show 0 ≤ heterogeneousMass (fun k => localInputMass (m k)) u from
    Finset.prod_nonneg (fun i _ => (localInputMass_valid (hm i).1 (hm i).2).1 (u i)))

theorem physicalCandidateHet_trace (m : ι → ℝ) (hm : ∀ i, m i ∈ Set.Icc 0 1) :
    (physicalCandidateHet m).trace = 1 := by
  unfold physicalCandidateHet rd
  rw [Matrix.trace_diagonal, ← Complex.ofReal_sum,
    heterogeneousMass_normalizes _ (fun i => (localInputMass_valid (hm i).1 (hm i).2).2)]
  exact Complex.ofReal_one

theorem receiver_physicalCandidateHet (p m : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (receiverHet p (physicalCandidateHet m) : Matrix (ι → B) (ι → B) ℂ) =
      rd (heterogeneousMass (fun i => localReceiverMass (p i) (m i))) := by
  ext b b'
  unfold receiverHet physicalCandidateHet rd
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have h (x : ι → A) :
      (∏ k, receiverCoeffHet (p k) (b k) (b' k) (x k) (x k)) *
        (heterogeneousMass (fun i => localInputMass (m i)) x : ℂ) =
        ∏ k, receiverCoeffHet (p k) (b k) (b' k) (x k) (x k) * (localInputMass (m k) (x k) : ℂ) := by
    unfold heterogeneousMass
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun k i => receiverCoeffHet (p k) (b k) (b' k) i i * (localInputMass (m k) i : ℂ))]
  simp_rw [local_receiver_candidateHet (hp _).1 (hp _).2]
  by_cases he : b=b'
  · subst b'
    simp [heterogeneousMass, Complex.ofReal_prod]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

theorem environment_physicalCandidateHet (p m : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    (environmentHet p (physicalCandidateHet m) : Matrix (ι → E) (ι → E) ℂ) =
      rd (heterogeneousMass (fun i => localEnvironmentMass (p i) (m i))) := by
  ext b b'
  unfold environmentHet physicalCandidateHet rd
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have h (x : ι → A) :
      (∏ k, environmentCoeffHet (p k) (b k) (b' k) (x k) (x k)) *
        (heterogeneousMass (fun i => localInputMass (m i)) x : ℂ) =
        ∏ k, environmentCoeffHet (p k) (b k) (b' k) (x k) (x k) * (localInputMass (m k) (x k) : ℂ) := by
    unfold heterogeneousMass
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun k i => environmentCoeffHet (p k) (b k) (b' k) i i * (localInputMass (m k) i : ℂ))]
  simp_rw [local_environment_candidateHet (hp _).1 (hp _).2]
  by_cases he : b=b'
  · subst b'
    simp [heterogeneousMass, Complex.ofReal_prod]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp he
    rw [ite_eq_right he]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    simp [hk]

theorem weighted_physical_product_attainment
    (p x : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (hx : ∀ i, x i ∈ Set.Ioo (p i) 1)
    (hstat : ∀ i, Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i) =
      x i*(1-x i)/(x i-p i)) :
    ∃ (ρ : Matrix (ι → A) (ι → A) ℂ) (hρ : ρ.PosSemidef),
      ρ.trace = 1 ∧
      matEntropy (receiver_psdHet p hρ).isHermitian -
        matEntropy (environment_psdHet p hρ).isHermitian =
      ∑ i, Real.log (x i+Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) := by
  let m i := (x i-p i)/(1-p i)
  have hm : ∀ i, m i ∈ Set.Icc 0 1 := fun i => by
    have h := scalar_optimum_entropy (hp0 i) (hp1 i) (hx i).1 (hx i).2 (hstat i)
    exact ⟨h.1.le,h.2.1.le⟩
  have hp : ∀ i, p i ∈ Set.Icc 0 1 := fun i => ⟨(hp0 i).le,(hp1 i).le⟩
  let ρ := physicalCandidateHet m
  have hρ : ρ.PosSemidef := physicalCandidateHet_psd m hm
  refine ⟨ρ,hρ,physicalCandidateHet_trace m hm,?_⟩
  have hR := receiver_physicalCandidateHet p m hp
  have hE := environment_physicalCandidateHet p m hp
  rw [PlatypusOneSiteBudget.entropy_congr (receiver_psdHet p hρ).isHermitian (rd_herm _) hR,
    PlatypusOneSiteBudget.entropy_congr (environment_psdHet p hρ).isHermitian (rd_herm _) hE,
    diagonal_entropy,diagonal_entropy]
  exact (heterogeneous_product_candidate p x hp0 hp1 hx hstat).2.2

#print axioms local_receiver_candidateHet
#print axioms local_environment_candidateHet
#print axioms receiver_physicalCandidateHet
#print axioms environment_physicalCandidateHet
#print axioms weighted_physical_product_attainment
end HeterogeneousPlatypus
