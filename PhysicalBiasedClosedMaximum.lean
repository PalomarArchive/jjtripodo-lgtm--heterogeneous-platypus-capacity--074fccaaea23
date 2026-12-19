module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
public import Mathlib.Analysis.Matrix.Order
public import PlatypusGibbsDensity
public import PhysicalBiasedCoherentMaximum
public import PhysicalBiasedInteriorAll
public import PhysicalBiasedEndpointAttainment

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset Set Filter
open PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusSpectralEffects PlatypusUnitaryTesting PlatypusGibbsDensity
open scoped ComplexOrder Topology Matrix.Norms.L2Operator

section
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def entropyCFC (A : Matrix κ κ ℂ) : ℝ :=
  (cfc Real.negMulLog A).trace.re

theorem matEntropy_eq_entropyCFC {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    matEntropy hA = entropyCFC A := by
  have hc : cfc Real.negMulLog A = spectralMatrix hA Real.negMulLog := by
    rw [hA.cfc_eq]
    unfold spectralMatrix
    rw [expansion_eq_conjugate]
    simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, Function.comp_def]
  unfold matEntropy entropyCFC
  rw [hc]
  conv_lhs => enter [1, 1, 1, 1]; rw [← spectralMatrix_id hA]
  rw [spectralMatrix_mul]
  have ht := spectral_trace hA Real.negMulLog
  have ht' := spectral_trace hA (fun i => id i * Real.log i)
  rw [ht, ht', Complex.re_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [Real.negMulLog]

theorem density_spectrum_unitHet {A : Matrix κ κ ℂ} (hA : A.PosSemidef) (htr : A.trace = 1) :
    spectrum ℝ A ⊆ Icc 0 1 := by
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i,rfl⟩
  refine ⟨hA.eigenvalues_nonneg i,?_⟩
  have ht := congrArg Complex.re (hA.isHermitian.trace_eq_sum_eigenvalues)
  simp only [htr,Complex.one_re,Complex.re_sum] at ht
  rw [ht]
  exact Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)

theorem entropyCFC_cont_densityHet :
    ContinuousOn (entropyCFC (κ := κ)) {A | A.PosSemidef ∧ A.trace = 1} := by
  have hc := continuousOn_cfc (Matrix κ κ ℂ) (isCompact_Icc (a := (0:ℝ)) (b := 1))
    Real.negMulLog Real.continuous_negMulLog.continuousOn
  have hg : Continuous (fun X : Matrix κ κ ℂ => X.trace.re) := by
    unfold Matrix.trace
    fun_prop
  exact (hg.comp_continuousOn hc).mono (fun A h => ⟨h.1.isHermitian, density_spectrum_unitHet h.1 h.2⟩)
end

#print axioms matEntropy_eq_entropyCFC
#print axioms entropyCFC_cont_densityHet
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open PlatypusChannel

theorem continuous_ampHet (b : B) (e : E) (i : A) : Continuous (fun p : ℝ => ampHet p b e i) := by
  unfold ampHet
  split
  · split
    · fun_prop
    · split <;> fun_prop
  · split <;> fun_prop

theorem continuous_receiverCoeffHet (b b' : B) (i j : A) :
    Continuous (fun p : ℝ => receiverCoeffHet p b b' i j) := by
  unfold receiverCoeffHet
  exact continuous_finsetSum _ (fun e _ => (continuous_ampHet b e i).mul (continuous_ampHet b' e j))

theorem continuous_environmentCoeffHet (e e' : E) (i j : A) :
    Continuous (fun p : ℝ => environmentCoeffHet p e e' i j) := by
  unfold environmentCoeffHet
  exact continuous_finsetSum _ (fun b _ => (continuous_ampHet b e i).mul (continuous_ampHet b e' j))

theorem continuous_receiverHet (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Continuous (fun p : ι → ℝ => (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ)) := by
  apply continuous_pi
  intro b
  apply continuous_pi
  intro b'
  unfold receiverHet
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul _ continuous_const
  exact continuous_finsetProd _ (fun k _ => (continuous_receiverCoeffHet (b k) (b' k) (x k) (y k)).comp
    (continuous_apply k))

theorem continuous_environmentHet (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Continuous (fun p : ι → ℝ => (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ)) := by
  apply continuous_pi
  intro e
  apply continuous_pi
  intro e'
  unfold environmentHet
  apply continuous_finsetSum
  intro x _
  apply continuous_finsetSum
  intro y _
  apply Continuous.mul _ continuous_const
  exact continuous_finsetProd _ (fun k _ => (continuous_environmentCoeffHet (e k) (e' k) (x k) (y k)).comp
    (continuous_apply k))

noncomputable def coherentCFC (p : ι → ℝ) (ρ : Matrix (ι → A) (ι → A) ℂ) : ℝ :=
  entropyCFC (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ) -
    entropyCFC (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ)

theorem coherentCFC_eq (p : ι → ℝ) {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    coherentCFC p ρ = biasedCoherentNats p hρ := by
  unfold coherentCFC biasedCoherentNats
  exact congrArg₂ (fun x y : ℝ => x-y)
    (matEntropy_eq_entropyCFC (receiver_psdHet p hρ).isHermitian).symm
    (matEntropy_eq_entropyCFC (environment_psdHet p hρ).isHermitian).symm

theorem continuousOn_coherentCFC {ρ : Matrix (ι → A) (ι → A) ℂ}
    (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    ContinuousOn (fun p => coherentCFC p ρ) {p : ι → ℝ | ∀ i, p i ∈ Icc (0:ℝ) 1} := by
  apply ContinuousOn.sub
  · apply entropyCFC_cont_densityHet.comp (continuous_receiverHet ρ).continuousOn
    intro p hp
    exact ⟨receiver_psdHet p hρ, (receiver_traceHet p (fun i => (hp i).1) (fun i => (hp i).2) ρ).trans hρ1⟩
  · apply entropyCFC_cont_densityHet.comp (continuous_environmentHet ρ).continuousOn
    intro p hp
    exact ⟨environment_psdHet p hρ, (environment_traceHet p (fun i => (hp i).1) (fun i => (hp i).2) ρ).trans hρ1⟩

#print axioms continuousOn_coherentCFC
noncomputable def endpointPathHet (p : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  if p i = 1 then t else p i

omit [Fintype ι] [DecidableEq ι] in
theorem endpointPath_at_oneHet (p : ι → ℝ) : endpointPathHet p 1 = p := by
  funext i
  unfold endpointPathHet
  split <;> rename_i h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_endpointPathHet (p : ι → ℝ) : Continuous (endpointPathHet p) := by
  apply continuous_pi
  intro i
  unfold endpointPathHet
  split <;> fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem endpointPath_interiorHet (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Ico (1/2:ℝ) 1) (i : ι) :
    endpointPathHet p t i ∈ Set.Ico (1/2:ℝ) 1 := by
  unfold endpointPathHet
  split
  · exact ht
  · rename_i h
    exact ⟨(hp i).1,lt_of_le_of_ne (hp i).2 h⟩

theorem endpointPath_coherent_limitHet (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1)
    (ρ : BiasedDensity ι) :
    Tendsto (fun t => biasedCoherentNatsOnDensity (endpointPathHet p t) ρ)
      (𝓝[<] (1:ℝ)) (𝓝 (biasedCoherentNatsOnDensity p ρ)) := by
  have hAt := ((continuous_endpointPathHet p).continuousAt (x := (1:ℝ))).tendsto
  rw [endpointPath_at_oneHet] at hAt
  have hP : Tendsto (endpointPathHet p) (𝓝[<] (1:ℝ))
      (𝓝[{p : ι → ℝ | ∀ i, p i ∈ Icc (0:ℝ) 1}] p) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hAt.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with t ht hₜ
    intro i
    have h := endpointPath_interiorHet p hp ⟨hₜ.le,ht⟩ i
    exact ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans h.1,h.2.le⟩
  have hC := continuousOn_coherentCFC ρ.2.1 ρ.2.2 p
    (fun i => ⟨(show (0:ℝ) ≤ 1/2 by norm_num).trans (hp i).1,(hp i).2⟩)
  have h := hC.tendsto.comp hP
  change Tendsto (fun t => coherentCFC (endpointPathHet p t) ρ.val) _ (𝓝 (coherentCFC p ρ.val)) at h
  have he : (fun t => coherentCFC (endpointPathHet p t) ρ.val) =
      (fun t => biasedCoherentNatsOnDensity (endpointPathHet p t) ρ) := by
    funext t
    exact coherentCFC_eq (endpointPathHet p t) ρ.2.1
  rw [he,coherentCFC_eq p ρ.2.1] at h
  exact h

omit [DecidableEq ι] in
theorem endpointPath_scalar_limitHet (p : ι → ℝ) :
    Tendsto (fun t => ∑ i, Real.log (scalarCapacityValue (endpointPathHet p t i)))
      (𝓝[<] (1:ℝ)) (𝓝 (∑ i, Real.log (scalarCapacityValue (p i)))) := by
  apply tendsto_finsetSum
  intro i _
  by_cases hi : p i = 1
  · simp only [endpointPathHet,hi,ite_true,scalarCapacityValue_at_one]
    exact (Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp scalarCapacityValue_tendsto_one
  · simp only [endpointPathHet,hi,ite_false]
    exact tendsto_const_nhds

theorem weighted_physical_coherent_upper_closedHet
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) (ρ : BiasedDensity ι) :
    biasedCoherentNatsOnDensity p ρ ≤ ∑ i, Real.log (scalarCapacityValue (p i)) := by
  refine le_of_tendsto_of_tendsto (endpointPath_coherent_limitHet p hp ρ) (endpointPath_scalar_limitHet p) ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds (show (1/2:ℝ)<1 by norm_num)).filter_mono
    (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)] with t ht hₜ
  exact (weighted_physical_coherent_nats_maximum (endpointPathHet p t)
    (endpointPath_interiorHet p hp ⟨hₜ.le,ht⟩)).2 (Set.mem_range_self ρ)

#print axioms endpointPath_coherent_limitHet
#print axioms weighted_physical_coherent_upper_closedHet

theorem weighted_physical_coherent_nats_maximum_closedHet
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (1/2:ℝ) 1) :
    IsGreatest (Set.range (biasedCoherentNatsOnDensity p))
      (∑ i, Real.log (scalarCapacityValue (p i))) := by
  refine ⟨closed_weighted_physical_product_attainment p hp,?_⟩
  rintro _ ⟨ρ,rfl⟩
  exact weighted_physical_coherent_upper_closedHet p hp ρ

omit [Fintype ι] [DecidableEq ι] in
theorem normalizeBiasHet_range_closed (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    normalizeBiasHet p i ∈ Set.Icc (1/2) 1 := by
  unfold normalizeBiasHet paramFlipHet
  by_cases hi : p i < 1/2
  · simp only [hi,decide_true,ite_true]
    exact ⟨by linarith, by linarith [(hp i).1]⟩
  · simp only [hi,decide_false, Bool.false_eq_true, ite_false]
    exact ⟨le_of_not_gt hi,(hp i).2⟩

theorem weighted_physical_coherent_nats_maximum_all_closed (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (biasedCoherentNatsOnDensity p))
      (∑ i, Real.log (scalarCapacityValue (normalizeBiasHet p i))) := by
  have h := weighted_physical_coherent_nats_maximum_closedHet
    (normalizeBiasHet p) (normalizeBiasHet_range_closed p hp)
  change IsGreatest (Set.range (biasedCoherentNatsOnDensity
    (paramFlipHet p (fun i => decide (p i < 1/2))))) _ at h
  rwa [coherentNatsOnDensity_range_flipHet] at h

theorem weighted_physical_coherent_bits_maximum_all_closed (p : ι → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (biasedCoherentBitsOnDensity p))
      ((∑ i, Real.log (scalarCapacityValue (normalizeBiasHet p i)))/Real.log 2) := by
  let h := weighted_physical_coherent_nats_maximum_all_closed p hp
  refine ⟨?_,?_⟩
  · obtain ⟨ρ,hρ⟩ := h.1
    exact ⟨ρ, congrArg (fun z => z / Real.log 2) hρ⟩
  · rintro a ⟨ρ,rfl⟩
    exact div_le_div_of_nonneg_right (h.2 (Set.mem_range_self ρ)) (Real.log_nonneg (by norm_num))

theorem homogeneous_biased_all_uses_closed (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    homogeneousBiasedQ p n = (n:ℝ)*(Real.log (scalarCapacityValue (if p < 1/2 then 1-p else p))/Real.log 2) := by
  have h := weighted_physical_coherent_bits_maximum_all_closed (fun _ : Fin n => p) (fun _ => hp)
  simpa [homogeneousBiasedQ,normalizeBiasHet,paramFlipHet,decide_eq_true_eq,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_div_assoc] using h.csSup_eq

theorem homogeneous_biased_regularized_bits_closed (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    homogeneousBiasedRegularizedBits p = Real.log (scalarCapacityValue (if p < 1/2 then 1-p else p))/Real.log 2 := by
  have h (n : ℕ) : homogeneousBiasedQ p (n+1) / ((n:ℝ)+1) =
      Real.log (scalarCapacityValue (if p < 1/2 then 1-p else p))/Real.log 2 := by
    rw [homogeneous_biased_all_uses_closed p hp,Nat.cast_add,Nat.cast_one,mul_comm (((n:ℝ)+1))]
    exact mul_div_cancel_right₀ _ (by positivity)
  unfold homogeneousBiasedRegularizedBits
  refine IsGreatest.csSup_eq ⟨⟨0,h 0⟩,?_⟩
  rintro a ⟨n,rfl⟩
  exact (h n).le

#print axioms weighted_physical_coherent_nats_maximum_all_closed
#print axioms weighted_physical_coherent_bits_maximum_all_closed
#print axioms homogeneous_biased_all_uses_closed
#print axioms homogeneous_biased_regularized_bits_closed

end

end HeterogeneousPlatypus