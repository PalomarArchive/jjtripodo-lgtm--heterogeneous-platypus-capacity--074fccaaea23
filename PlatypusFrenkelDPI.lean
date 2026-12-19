module
public import PlatypusHockeyScaling

@[expose] public section
namespace PlatypusFrenkelDPI
open Matrix Set MeasureTheory PlatypusSpectralEffects PlatypusHockeyScaling
open PlatypusMatrixLogWeights PlatypusInertiaResolvent PlatypusFrenkelEntropy
open scoped ComplexOrder BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
theorem pairing_sub (A B P : CMat ι) :
    pairing (A - B) P = pairing A P - pairing B P := by
  simp only [pairing, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

theorem positiveTrace_postprocess
    {A B : CMat ι} {A' B' : CMat κ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hA' : A'.IsHermitian) (hB' : B'.IsHermitian)
    (hlift : ∀ P' : CMat κ, Effect P' →
      ∃ P : CMat ι, Effect P ∧ pairing A P = pairing A' P' ∧ pairing B P = pairing B' P')
    (t : ℝ) :
    positiveTrace (hA'.sub (smul_hermitian hB' t)) ≤
      positiveTrace (hA.sub (smul_hermitian hB t)) := by
  have hmax := positiveTrace_effectValues (hA'.sub (smul_hermitian hB' t))
  obtain ⟨P', hP', hz⟩ := hmax.1
  obtain ⟨P, hP, ha, hb⟩ := hlift P' hP'
  have he : pairing (A - (t : ℂ) • B) P = pairing (A' - (t : ℂ) • B') P' := by
    simp only [pairing_sub, pairing_real_smul, ha, hb]
  rw [hz, ← he]
  exact (positiveTrace_effectValues (hA.sub (smul_hermitian hB t))).2 ⟨P, hP, rfl⟩

/-- Data processing of Umegaki relative entropy for an effect-lifting
pair transformation. Kernel support and trace preservation are explicit;
the proof uses the corrected integral, not continuity through infinity. -/
theorem relativeEntropy_postprocess {A B : CMat ι} {A' B' : CMat κ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hA' : A'.PosSemidef) (hB' : B'.PosSemidef)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0)
    (hz' : ∀ i, hB'.isHermitian.eigenvalues i = 0 → spectralWeight A' hB'.isHermitian i = 0)
    (htrace : A'.trace.re = A.trace.re)
    (hlift : ∀ P' : CMat κ, Effect P' →
      ∃ P : CMat ι, Effect P ∧ pairing A P = pairing A' P' ∧ pairing B P = pairing B' P') :
    entropyDifference A' B' hA'.isHermitian hB'.isHermitian ≤
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have h := frenkel_corrected_supported hA hB hz
  have h' := frenkel_corrected_supported hA' hB' hz'
  rw [← h.2, ← h'.2]
  apply setIntegral_mono_on h'.1 h.1 measurableSet_Ioi
  intro t ht
  unfold correctedHockey
  rw [htrace]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (positiveTrace_postprocess hA.isHermitian hB.isHermitian
      hA'.isHermitian hB'.isHermitian hlift t) _) ht.le

#print axioms relativeEntropy_postprocess
end PlatypusFrenkelDPI
