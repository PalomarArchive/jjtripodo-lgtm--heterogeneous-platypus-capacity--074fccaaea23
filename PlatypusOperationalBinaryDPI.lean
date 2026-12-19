module

public import PlatypusOperationalBellTest
public import PlatypusReverseProfile
public import PhysicalGibbsCompression

@[expose] public section

/-! An actual two-outcome effect on arbitrary finite complex matrices
instantiates the pinned Frenkel DPI. The reference support condition is
spectral, explicit, and admits singular reference density operators. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set
open PlatypusSpectralEffects PlatypusReverseProfile PlatypusFrenkelMajorant
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent PlatypusHockeyScaling
open PlatypusFrenkelEntropy PlatypusMatrixLogWeights PlatypusDiagonalFunctional PlatypusInertiaHermitian
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effect_of_psd_complement {P : Matrix ι ι ℂ}
    (hP : P.PosSemidef) (hC : (1-P).PosSemidef) : Effect P := by
  intro v
  have hp := hP.dotProduct_mulVec_nonneg v
  have hc := hC.dotProduct_mulVec_nonneg v
  have hleft : 0 ≤ (quad P v).re := by
    rw [quad_dot]
    exact (Complex.nonneg_iff.mp hp).1
  have hright : 0 ≤ (quad (1-P) v).re := by
    rw [quad_dot]
    exact (Complex.nonneg_iff.mp hc).1
  rw [quad_sub,Complex.sub_re,quad_identity] at hright
  exact ⟨hleft,sub_nonneg.mp hright⟩

noncomputable def binaryMass (A P : Matrix ι ι ℂ) (b : Bool) : ℝ :=
  if b then pairing A P else A.trace.re - pairing A P

noncomputable def binaryReadout (A P : Matrix ι ι ℂ) : Matrix Bool Bool ℂ :=
  rd (binaryMass A P)

noncomputable def binaryLift (P : Matrix ι ι ℂ) (Q : Matrix Bool Bool ℂ) : Matrix ι ι ℂ :=
  (((Q true true).re : ℂ) • P)+(((Q false false).re : ℂ) • (1-P))

theorem binaryLift_effect {P : Matrix ι ι ℂ} (hP : Effect P) {Q : Matrix Bool Bool ℂ}
    (hQ : Effect Q) : Effect (binaryLift P Q) := by
  intro z
  have hqT := HeterogeneousPlatypus.effect_diagonal_re Q hQ true
  have hqF := HeterogeneousPlatypus.effect_diagonal_re Q hQ false
  have hzP := hP z
  have hzC := effect_complement hP z
  have he : (quad (binaryLift P Q) z).re =
      (Q true true).re * (quad P z).re + (Q false false).re * (quad (1-P) z).re := by
    unfold binaryLift
    have hadd (A B : Matrix ι ι ℂ) : quad (A+B) z = quad A z + quad B z := by
      simp only [quad_dot,Matrix.add_mulVec,dotProduct_add]
    rw [hadd,Complex.add_re,quad_real_smul,quad_real_smul]
  rw [he]
  refine ⟨add_nonneg (mul_nonneg hqT.1 hzP.1) (mul_nonneg hqF.1 hzC.1),?_⟩
  have hT := mul_le_mul_of_nonneg_right hqT.2 hzP.1
  have hF := mul_le_mul_of_nonneg_right hqF.2 hzC.1
  rw [quad_sub,Complex.sub_re,quad_identity] at hF ⊢
  linarith only [hT,hF]

theorem binaryLift_pairing (A P : Matrix ι ι ℂ) (Q : Matrix Bool Bool ℂ) :
    pairing A (binaryLift P Q) = pairing (binaryReadout A P) Q := by
  have hpair :
      pairing A (binaryLift P Q) = (Q true true).re * pairing A P +
        (Q false false).re * pairing A (1-P) := by
    unfold binaryLift
    simp only [pairing_trace,mul_add,Matrix.trace_add,Complex.add_re,Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  rw [hpair,pairing_complement]
  simp [binaryReadout,binaryMass,rd,pairing,Complex.mul_re]
  ring

omit [DecidableEq ι] in
theorem binaryReadout_trace (A P : Matrix ι ι ℂ) : (binaryReadout A P).trace.re = A.trace.re := by
  simp [binaryReadout,binaryMass,rd,Matrix.trace_diagonal]

theorem binaryReadout_psd {A P : Matrix ι ι ℂ} (hA : A.PosSemidef) (hP : Effect P) :
    (binaryReadout A P).PosSemidef := by
  unfold binaryReadout rd
  apply Matrix.PosSemidef.diagonal
  intro b
  apply Complex.zero_le_real.mpr
  cases b
  · have h := pairing_psd_nonneg hA (effect_complement hP)
    rw [pairing_complement] at h
    exact h
  · exact pairing_psd_nonneg hA hP

omit [DecidableEq ι] in
theorem binaryReadout_pd {B P : Matrix ι ι ℂ} (hB1 : B.trace.re = 1)
    (hq : pairing B P ∈ Ioo (0:ℝ) 1) : (binaryReadout B P).PosDef := by
  unfold binaryReadout rd
  apply Matrix.PosDef.diagonal
  intro b
  apply Complex.zero_lt_real.mpr
  cases b <;> simp [binaryMass,hB1,hq.1,sub_pos.mpr hq.2]

/-- Physical binary measurement DPI with explicit support on the ambient
pair. `A` and `B` may both be singular. If `B` is faithful, `hz` is
vacuous; `0<q<1` makes the binary reference faithful. -/
theorem binary_measurement_relative_entropy
    {A B P : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hP : Effect P)
    (hA1 : A.trace.re = 1) (hB1 : B.trace.re = 1)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0)
    (hq : pairing B P ∈ Ioo (0:ℝ) 1) :
    bernoulliRelEnt (pairing A P) (pairing B P) ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have hA' := binaryReadout_psd hA hP
  have hB' := binaryReadout_pd hB1 hq
  have hDP := PlatypusFrenkelDPI.relativeEntropy_postprocess
    hA hB hA' hB'.posSemidef hz
    (fun i hi => ((hB'.eigenvalues_pos i).ne' hi).elim) (binaryReadout_trace A P)
    (fun Q hQ => ⟨binaryLift P Q,binaryLift_effect hP hQ,binaryLift_pairing A P Q,binaryLift_pairing B P Q⟩)
  have he : entropyDifference (binaryReadout A P) (binaryReadout B P)
      hA'.isHermitian hB'.isHermitian = bernoulliRelEnt (pairing A P) (pairing B P) := by
    unfold binaryReadout
    rw [HeterogeneousPlatypus.entropyDifference_realDiagonal]
    simp [bernoulliRelEnt,binaryMass,hA1,hB1]
    ring
  exact he ▸ hDP

theorem bell_measurement_relative_entropy [Nonempty ι] {A R : Matrix (ι × ι) (ι × ι) ℂ}
    (hA : A.PosSemidef) (hR : R.PosSemidef)
    (hA1 : A.trace.re = 1) (hR1 : R.trace.re = 1)
    (hz : ∀ i, hR.isHermitian.eigenvalues i = 0 → spectralWeight A hR.isHermitian i = 0)
    (hq : pairing R bellEffect ∈ Ioo (0:ℝ) 1) :
    bernoulliRelEnt (pairing A bellEffect) (pairing R bellEffect) ≤
      entropyDifference A R hA.isHermitian hR.isHermitian := by
  exact binary_measurement_relative_entropy hA hR
    (effect_of_psd_complement bellEffect_psd complement_bellEffect_psd) hA1 hR1 hz hq

#print axioms effect_of_psd_complement
#print axioms binary_measurement_relative_entropy
#print axioms bell_measurement_relative_entropy
end HeterogeneousPlatypus.OperationalConverse
