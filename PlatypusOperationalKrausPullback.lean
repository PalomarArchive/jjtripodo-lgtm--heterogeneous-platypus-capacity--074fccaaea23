module

public import PlatypusOperationalBinaryDPI
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! The actual finite Kraus decoder pulls back the Bell effect to the
predecoder register. No second decoder entropy inequality is required. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set
open PlatypusSpectralEffects PlatypusFrenkelEntropy PlatypusMatrixLogWeights
open PlatypusInertiaResolvent
open scoped Kronecker ComplexOrder
variable {α ι κ η : Type*} [Fintype α] [Fintype ι] [Fintype κ] [Fintype η]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq η]

noncomputable def krausApply (K : α → Matrix κ η ℂ) (A : Matrix η η ℂ) : Matrix κ κ ℂ :=
  ∑ a, K a * A * (K a)ᴴ

noncomputable def krausPull (K : α → Matrix κ η ℂ) (P : Matrix κ κ ℂ) : Matrix η η ℂ :=
  ∑ a, (K a)ᴴ * P * K a

omit [DecidableEq κ] [DecidableEq η] in
theorem krausPull_psd {K : α → Matrix κ η ℂ} {P : Matrix κ κ ℂ} (hP : P.PosSemidef) :
    (krausPull K P).PosSemidef :=
  Matrix.posSemidef_sum _ (fun i _ => hP.conjTranspose_mul_mul_same (K i))

omit [Fintype η] in
theorem krausPull_complement (K : α → Matrix κ η ℂ)
    (hK : (∑ a, (K a)ᴴ * K a) = 1) (P : Matrix κ κ ℂ) :
    krausPull K (1-P) = 1-krausPull K P := by
  unfold krausPull
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
  rw [hK]

theorem krausPull_effect (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {P : Matrix κ κ ℂ} (hP : P.PosSemidef) (hPc : (1-P).PosSemidef) :
    Effect (krausPull K P) := by
  apply effect_of_psd_complement (krausPull_psd hP)
  rw [← krausPull_complement K hK]
  exact krausPull_psd hPc

omit [DecidableEq κ] [DecidableEq η] in
theorem krausPull_trace_pair (K : α → Matrix κ η ℂ) (A : Matrix η η ℂ) (P : Matrix κ κ ℂ) :
    (A * krausPull K P).trace = (krausApply K A * P).trace := by
  unfold krausPull krausApply
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem krausApply_trace (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    (A : Matrix η η ℂ) : (krausApply K A).trace = A.trace := by
  have h := (krausPull_trace_pair K A 1).symm
  simpa [krausPull,hK] using h

noncomputable def liftedDecoder (K : α → Matrix κ η ℂ) (a : α) :
    Matrix (ι × κ) (ι × η) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ K a

omit [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem sum_fixed_kronecker (C : Matrix ι ι ℂ) (S : α → Matrix η η ℂ) :
    (∑ a, C ⊗ₖ S a) = C ⊗ₖ (∑ a, S a) := by
  ext i j
  simp [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

omit [DecidableEq κ] [Fintype η] in
theorem liftedDecoder_complete (K : α → Matrix κ η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1) :
    (∑ a, (liftedDecoder (ι := ι) K a)ᴴ * liftedDecoder K a) = 1 := by
  unfold liftedDecoder
  simp_rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,
    sum_fixed_kronecker,hK,one_kronecker_one]

noncomputable def uniformCode [Nonempty ι] : Matrix ι ι ℂ :=
  (((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ))

omit [DecidableEq η] [Fintype κ] [DecidableEq κ] in
theorem liftedDecoder_reference (C : Matrix ι ι ℂ) (K : α → Matrix κ η ℂ) (R : Matrix η η ℂ) :
    krausApply (liftedDecoder K) (C ⊗ₖ R) = C ⊗ₖ krausApply K R := by
  unfold krausApply liftedDecoder
  simp_rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,mul_one,
    sum_fixed_kronecker]

theorem uniformCode_trace [Nonempty ι] : (uniformCode (ι := ι)).trace = 1 := by
  unfold uniformCode
  rw [Matrix.trace_smul, Matrix.trace_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card ι ≠ 0))

theorem uniformCode_pd [Nonempty ι] : (uniformCode (ι := ι)).PosDef := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have he : uniformCode (ι := ι) =
      Matrix.diagonal (fun _ : ι => (((Fintype.card ι : ℝ)⁻¹):ℂ)) := by
    ext i j
    by_cases H : i=j <;> simp [uniformCode,H,Matrix.smul_apply]
  rw [he]
  apply Matrix.PosDef.diagonal
  intro i
  simpa only [Complex.ofReal_inv] using (Complex.zero_lt_real.mpr (inv_pos.mpr hc))

theorem uniformCode_kronecker_eq_bellReference [Nonempty ι] (R : Matrix ι ι ℂ) :
    uniformCode (ι := ι) ⊗ₖ R = bellReference R := by
  ext i j
  by_cases H : i.1=j.1 <;> simp [kroneckerMap_apply,uniformCode,bellReference,H,Matrix.smul_apply]

/-- Actual pulled Bell measurement, across a dimension-changing decoder.
Requires only reference support for the predecoder state, not a second
decoder data-processing premise. -/
theorem pulled_Bell_relative_entropy [Nonempty ι] (K : α → Matrix ι η ℂ)
    (hK : (∑ a, (K a)ᴴ * K a) = 1) {A : Matrix (ι × η) (ι × η) ℂ}
    (hA : A.PosSemidef) (hA1 : A.trace.re = 1) (R : Matrix η η ℂ) (hR : R.PosDef)
    (hR1 : R.trace = 1) (hM : 1 < (Fintype.card ι : ℝ)) :
    let B := uniformCode (ι := ι) ⊗ₖ R
    let hB := (uniformCode_pd (ι := ι)).kronecker hR
    let F := ((krausApply (liftedDecoder K) A)*bellEffect).trace.re
    bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  dsimp only
  let B := uniformCode (ι := ι) ⊗ₖ R
  let K' := liftedDecoder (ι := ι) K
  let P := krausPull K' bellEffect
  have hB := (uniformCode_pd (ι := ι)).kronecker hR
  have hP : Effect P := krausPull_effect K' (liftedDecoder_complete K hK)
    bellEffect_psd complement_bellEffect_psd
  have hB1 : B.trace.re = 1 := by
    unfold B; rw [trace_kronecker,uniformCode_trace,hR1,mul_one,Complex.one_re]
  have hRef : pairing B P = ((Fintype.card ι : ℝ)^2)⁻¹ := by
    rw [pairing_trace]
    change (B * krausPull K' bellEffect).trace.re = _
    rw [krausPull_trace_pair]
    unfold K' B
    rw [liftedDecoder_reference,uniformCode_kronecker_eq_bellReference]
    exact bell_reference_success _ ((krausApply_trace K hK R).trans hR1)
  have hTrue : pairing A P = ((krausApply K' A)*bellEffect).trace.re := by
    rw [pairing_trace]
    exact congrArg Complex.re (krausPull_trace_pair K' A bellEffect)
  have hq : pairing B P ∈ Ioo (0:ℝ) 1 := by
    rw [hRef]
    have hm2 : 1 < (Fintype.card ι : ℝ)^2 := by nlinarith
    exact ⟨inv_pos.mpr (by linarith),(inv_lt_one₀ (by linarith)).mpr hm2⟩
  have h := binary_measurement_relative_entropy hA hB.posSemidef hP hA1 hB1
    (fun i hi => ((hB.eigenvalues_pos i).ne' hi).elim) hq
  rw [hRef,hTrue] at h
  exact h

#print axioms krausPull_effect
#print axioms krausPull_trace_pair
#print axioms liftedDecoder_complete
#print axioms liftedDecoder_reference
#print axioms pulled_Bell_relative_entropy
end HeterogeneousPlatypus.OperationalConverse
