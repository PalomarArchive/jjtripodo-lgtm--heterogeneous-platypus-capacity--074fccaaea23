module
public import PlatypusFrenkelMidpoint

@[expose] public section
namespace PlatypusHockeyScaling
open Matrix Set MeasureTheory PlatypusSpectralEffects PlatypusUnitaryTesting PlatypusMatrixLogWeights
open PlatypusInertiaResolvent PlatypusFrenkelCommonLog PlatypusFrenkelEntropy
open scoped ComplexOrder BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def positiveTrace {H : CMat ι} (hH : H.IsHermitian) : ℝ :=
  PlatypusTestingCurve.posTrace hH.eigenvalues

def effectValues (H : CMat ι) : Set ℝ :=
  {z | ∃ P : CMat ι, Effect P ∧ z = pairing H P}

theorem positiveTrace_effectValues {H : CMat ι} (hH : H.IsHermitian) :
    IsGreatest (effectValues H) (positiveTrace hH) := by
  let U : CMat ι := hH.eigenvectorUnitary
  have h1 : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have h2 : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hh := effect_max_of_unitary U (cols_of_adjoint_mul U h1) (rows_of_mul_adjoint U h2) hH.eigenvalues
  change IsGreatest (effectValues (spectralMatrix hH id)) (positiveTrace hH) at hh
  rwa [spectralMatrix_id] at hh

omit [DecidableEq ι] in
theorem pairing_real_smul (H P : CMat ι) (s : ℝ) :
    pairing ((s : ℂ) • H) P = s * pairing H P := by
  have hzero : pairing (0 : CMat ι) P = 0 := by simp [pairing]
  simpa only [sub_zero, hzero] using pair_pencil H 0 P s

theorem positiveTrace_smul {H : CMat ι} (hH : H.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    positiveTrace (smul_hermitian hH s) = s * positiveTrace hH := by
  apply (positiveTrace_effectValues (smul_hermitian hH s)).unique
  have h := positiveTrace_effectValues hH
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP, he⟩ := h.1
    exact ⟨P, hP, by rw [pairing_real_smul, he]⟩
  · rintro _ ⟨P, hP, rfl⟩
    rw [pairing_real_smul]
    exact mul_le_mul_of_nonneg_left (h.2 ⟨P, hP, rfl⟩) hs

theorem actual_hockey {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    hockey A B hA hB t =
      t⁻¹ * positiveTrace (hA.sub (smul_hermitian hB t)) := by
  have he : pencil A B t = ((t⁻¹ : ℝ) : ℂ) • (A - (t : ℂ) • B) := by
    have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    simp only [pencil, smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hn, one_smul]
  have hv := positiveTrace_smul (hA.sub (smul_hermitian hB t)) (inv_nonneg.mpr ht.le)
  have hL := positiveTrace_effectValues (pencil_hermitian hA hB t)
  let z := hockey A B hA hB t
  have hL' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) z) he) hL
  exact (hL'.unique (positiveTrace_effectValues (smul_hermitian
    (hA.sub (smul_hermitian hB t)) t⁻¹))).trans hv

theorem positiveTrace_psd {H : CMat ι} (hH : H.PosSemidef) :
    positiveTrace hH.isHermitian = H.trace.re := by
  unfold positiveTrace PlatypusTestingCurve.posTrace
  rw [hH.isHermitian.trace_eq_sum_eigenvalues]
  change _ = Complex.reAddGroupHom (∑ i, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [max_eq_right (hH.eigenvalues_nonneg i)]
  rfl

theorem pairing_psd_nonneg {H P : CMat ι} (hH : H.PosSemidef) (hP : Effect P) :
    0 ≤ pairing H P := by
  let U : CMat ι := hH.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hH.isHermitian.eigenvectorUnitary
  have hnorm := cols_normalized U (cols_of_adjoint_mul U hU)
  have hh : 0 ≤ pairing (spectralMatrix hH.isHermitian id) P := by
    change 0 ≤ pairing (fun i j => ∑ k, (hH.isHermitian.eigenvalues k : ℂ) *
      Col U k i * star (Col U k j)) P
    rw [projector_pairing]
    exact Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hH.eigenvalues_nonneg i) (diag_test hP (hnorm i)).1)
  simpa only [spectralMatrix_id] using hh

theorem positiveTrace_smul_psd {H : CMat ι} (hH : H.PosSemidef) (s : ℝ) :
    positiveTrace (smul_hermitian hH.isHermitian s) = max 0 s * H.trace.re := by
  by_cases hs : 0 ≤ s
  · rw [positiveTrace_smul hH.isHermitian hs, max_eq_right hs, positiveTrace_psd hH]
  · rw [max_eq_left (le_of_not_ge hs), zero_mul]
    have ht := positiveTrace_effectValues (smul_hermitian hH.isHermitian s)
    obtain ⟨P, hP, h⟩ := ht.1
    rw [pairing_real_smul] at h
    apply le_antisymm
    · exact h.trans_le (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (pairing_psd_nonneg hH hP))
    · exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem hockey_self_exact {A : CMat ι} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    hockey A A hA.isHermitian hA.isHermitian t = t⁻¹ * (max 0 (1-t) * A.trace.re) := by
  rw [actual_hockey hA.isHermitian hA.isHermitian ht]
  have he : A - (t : ℂ) • A = (((1-t : ℝ) : ℂ) • A) := by
    rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
  let hX := hA.isHermitian.sub (smul_hermitian hA.isHermitian t)
  let z := positiveTrace hX
  have hL := positiveTrace_effectValues hX
  have hL' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) z) he) hL
  exact congrArg (fun x : ℝ => t⁻¹ * x) ((hL'.unique
    (positiveTrace_effectValues (smul_hermitian hA.isHermitian (1-t)))).trans
    (positiveTrace_smul_psd hA (1-t)))

theorem corrected_integrand {A B : CMat ι} (hA : A.PosSemidef) (hB : B.IsHermitian)
    {t : ℝ} (ht : 0 < t) :
    hockeyDifference A B hA.isHermitian hB t =
      (positiveTrace (hA.isHermitian.sub (smul_hermitian hB t)) - max 0 (1-t) * A.trace.re) / t := by
  rw [hockeyDifference, ite_eq_left ht, actual_hockey hA.isHermitian hB ht, hockey_self_exact hA ht]
  ring

noncomputable def correctedHockey {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  (positiveTrace (hA.sub (smul_hermitian hB t)) - max 0 (1-t) * A.trace.re) / t

/-- Exact corrected hockey-stick integral with unnormalized traces and
zero-weight singular eigenspaces, in the form used in the Platypus proof. -/
theorem frenkel_corrected_supported {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hzero : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    IntegrableOn (correctedHockey hA.isHermitian hB.isHermitian) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), correctedHockey hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  have h := frenkel_unsplit_supported hA hB hzero
  have he : hockeyDifference A B hA.isHermitian hB.isHermitian =
      (Ioi (0:ℝ)).indicator (correctedHockey hA.isHermitian hB.isHermitian) := by
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht), corrected_integrand hA hB.isHermitian ht]
      rfl
    · simp [Set.indicator, hockeyDifference, ht]
  rw [he] at h
  simp only [integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi] at h
  exact h

#print axioms frenkel_corrected_supported
#print axioms corrected_integrand
#print axioms positiveTrace_smul
#print axioms actual_hockey
end PlatypusHockeyScaling
