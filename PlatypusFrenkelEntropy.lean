module
public import PlatypusFrenkelCommonReal

@[expose] public section
namespace PlatypusFrenkelEntropy
open Matrix MeasureTheory PlatypusMatrixLogWeights PlatypusUnitaryTesting
open PlatypusFrenkelCommonReal PlatypusFrenkelCommonLog PlatypusInertiaResolvent
open scoped BigOperators ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_upper_psd {C : CMat ι} (hC : C.IsHermitian) {c : ℝ}
    (hu : ∀ i, hC.eigenvalues i ≤ c) : ((c : ℂ) • 1 - C).PosSemidef := by
  have hs : spectralMatrix hC (fun x => c-x) = (c : ℂ) • 1 - C := by
    have hh : spectralMatrix hC (fun x => c-x) + spectralMatrix hC id =
        spectralMatrix hC (fun _ => c) := by
      rw [← spectralMatrix_add]
      congr 1
      funext x
      simp
    rw [spectralMatrix_id, spectralMatrix_const] at hh
    exact eq_sub_of_add_eq hh
  rw [← hs]
  unfold spectralMatrix
  rw [expansion_eq_conjugate]
  have hp : (Matrix.diagonal (fun i => ((c - hC.eigenvalues i : ℝ) : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hu i))
  exact hp.mul_mul_conjTranspose_same (hC.eigenvectorUnitary : CMat ι)

theorem trace_common_log_split (A : CMat ι) {C : CMat ι} (hC : C.IsHermitian) (c : ℝ) :
    (A * spectralMatrix hC (fun x => Real.log c - Real.log x)).trace.re =
      Real.log c * A.trace.re - (A * spectralMatrix hC Real.log).trace.re := by
  have ht : A.trace.re = ∑ i, spectralWeight A hC i := by
    have h := trace_spectralMatrix A hC (fun _ => 1)
    rw [spectralMatrix_const, Complex.ofReal_one, one_smul, mul_one] at h
    simpa using h
  rw [trace_spectralMatrix, trace_spectralMatrix, ht, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => sub_mul _ _ _)

noncomputable def entropyDifference (A B : CMat ι) (hA : A.IsHermitian) (hB : B.IsHermitian) :=
  (A * spectralMatrix hA Real.log).trace.re - (A * spectralMatrix hB Real.log).trace.re

noncomputable def hockeyDifference (A B : CMat ι) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  if 0 < t then hockey A B hA hB t - hockey A A hA hA t else 0

/-- Frenkel's identity before splitting the integral at t=1.
No normalization of either trace is required. The cutoff form represents
the real integral over t>0 and keeps the singular A case (zero log weight). -/
theorem frenkel_unsplit_supported {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hzero : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    Integrable (hockeyDifference A B hA.isHermitian hB.isHermitian) ∧
    (∫ t : ℝ, hockeyDifference A B hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian := by
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  let c : ℝ := 1 + (∑ i, |a i|) + ∑ i, |b i|
  have hc : 0 < c := by
    have h₁ : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h₂ : 0 ≤ ∑ i, |b i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith
  have ha (i : ι) : a i ≤ c := by
    have h₁ : |a i| ≤ ∑ j, |a j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ j, |b j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith [le_abs_self (a i)]
  have hb (i : ι) : b i ≤ c := by
    have h₁ : |b i| ≤ ∑ j, |b j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    have h₂ : 0 ≤ ∑ j, |a j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp only [c]
    linarith [le_abs_self (b i)]
  have hca := common_real_log hA hA c hc (spectral_upper_psd hA.isHermitian ha) ha
    (fun i h => (spectralWeight_self_eq hA.isHermitian i).trans h)
  have hcb := common_real_log hA hB c hc (spectral_upper_psd hB.isHermitian hb) hb hzero
  have he : hockeyDifference A B hA.isHermitian hB.isHermitian =
      fun t => commonReal A B hA.isHermitian hB.isHermitian c t -
        commonReal A A hA.isHermitian hA.isHermitian c t := by
    funext t
    by_cases ht : 0 < t
    · simp only [hockeyDifference, commonReal, ht, ite_true]
      ring
    · simp [hockeyDifference, commonReal, ht]
  rw [he]
  refine ⟨hcb.1.sub hca.1, ?_⟩
  rw [integral_sub hcb.1 hca.1, hca.2, hcb.2, trace_common_log_split, trace_common_log_split]
  unfold entropyDifference
  ring

theorem frenkel_unsplit {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosDef) :
    Integrable (hockeyDifference A B hA.isHermitian hB.isHermitian) ∧
    (∫ t : ℝ, hockeyDifference A B hA.isHermitian hB.isHermitian t) =
      entropyDifference A B hA.isHermitian hB.isHermitian :=
  frenkel_unsplit_supported hA hB.posSemidef
    (fun i h => False.elim ((hB.eigenvalues_pos i).ne' h))

#print axioms frenkel_unsplit_supported
#print axioms frenkel_unsplit
end PlatypusFrenkelEntropy
