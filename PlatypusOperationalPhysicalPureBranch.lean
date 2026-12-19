module

public import PlatypusOperationalPureEntropy
public import PhysicalBiasedCoherentMaximum

@[expose] public section

/-! Physical all-word Stinespring calculation for a normalized pure
input purification. This proves the exact coherent-information bridge
needed by the operational finite-block converse. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset PlatypusChannel
open PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def physicalPureWord (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    Matrix ((ι → B) × (ι → E)) κ ℂ := isoMatrixHet p * ψ

noncomputable def regroupedPureWord (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    Matrix (κ × (ι → B)) (ι → E) ℂ :=
  fun rb e => physicalPureWord p ψ (rb.2,e) rb.1

noncomputable def purePredecoderState (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    Matrix (κ × (ι → B)) (κ × (ι → B)) ℂ :=
  regroupedPureWord p ψ * (regroupedPureWord p ψ)ᴴ

omit [DecidableEq κ] in
theorem physicalPureWord_fullOutput (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    fullOutputHet p (ψ * ψᴴ) = physicalPureWord p ψ * (physicalPureWord p ψ)ᴴ := by
  unfold fullOutputHet physicalPureWord
  simp only [conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq κ] in
theorem decodedMarginal_purePredecoderState (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    decodedMarginal (purePredecoderState p ψ) = receiverHet p (ψ*ψᴴ) := by
  ext b b'
  rw [receiver_sumHet,physicalPureWord_fullOutput]
  unfold decodedMarginal purePredecoderState
  simp only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    regroupedPureWord]
  exact Finset.sum_comm

omit [DecidableEq κ] in
theorem environment_regroupedPureWord (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    ((regroupedPureWord p ψ)ᴴ*regroupedPureWord p ψ)ᵀ = environmentHet p (ψ*ψᴴ) := by
  ext e e'
  rw [environment_sumHet,physicalPureWord_fullOutput]
  simp only [Matrix.transpose_apply,Matrix.sum_apply,Matrix.submatrix_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,regroupedPureWord,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_comm _ _))

omit [DecidableEq κ] in
theorem purePredecoderState_psd (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    (purePredecoderState p ψ).PosSemidef := posSemidef_self_mul_conjTranspose _

omit [DecidableEq κ] in
theorem purePredecoderState_trace (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ψ : Matrix (ι → A) κ ℂ) :
    (purePredecoderState p ψ).trace = (ψ*ψᴴ).trace := by
  rw [← decodedMarginal_trace,decodedMarginal_purePredecoderState,
    receiver_traceHet p (fun i => (hp i).1) (fun i => (hp i).2)]

theorem purePredecoderState_coherent_input (p : ι → ℝ) (ψ : Matrix (ι → A) κ ℂ) :
    let hA := purePredecoderState_psd p ψ
    let hM := decodedMarginal_psd hA
    matEntropy hM.isHermitian-matEntropy hA.isHermitian =
      biasedCoherentNats p (posSemidef_self_mul_conjTranspose ψ) := by
  dsimp only
  unfold biasedCoherentNats
  rw [PlatypusOneSiteBudget.entropy_congr _ _ (decodedMarginal_purePredecoderState p ψ)]
  have he := pure_gram_transpose_entropy_agrees (regroupedPureWord p ψ)
  have he' : matEntropy (purePredecoderState_psd p ψ).isHermitian =
      matEntropy (environment_psdHet p (posSemidef_self_mul_conjTranspose ψ)).isHermitian := by
    exact he.trans (PlatypusOneSiteBudget.entropy_congr _ _ (environment_regroupedPureWord p ψ))
  rw [he']

theorem purePredecoderState_optimized_bound
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2:ℝ) 1)
    (ψ : Matrix (ι → A) κ ℂ) (hψ : (ψ*ψᴴ).trace = 1) :
    let hA := purePredecoderState_psd p ψ
    matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian ≤
      ∑ i, Real.log (scalarCapacityValue (p i)) := by
  dsimp only
  rw [purePredecoderState_coherent_input]
  let ρ : BiasedDensity ι := ⟨ψ*ψᴴ,posSemidef_self_mul_conjTranspose ψ,hψ⟩
  exact (weighted_physical_coherent_nats_maximum p hp).2 (Set.mem_range_self ρ)

#print axioms decodedMarginal_purePredecoderState
#print axioms environment_regroupedPureWord
#print axioms purePredecoderState_coherent_input
#print axioms purePredecoderState_optimized_bound
end HeterogeneousPlatypus.OperationalConverse
