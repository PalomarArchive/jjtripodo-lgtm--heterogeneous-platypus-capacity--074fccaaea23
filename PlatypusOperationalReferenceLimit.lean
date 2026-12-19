module

public import PlatypusOperationalKrausPullback
public import PlatypusUnitaryEntropy

@[expose] public section

namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set Filter
open PlatypusSpectralComposition PlatypusUnitaryEntropy PlatypusDiagonalFunctional
open PlatypusMatrixLogWeights PlatypusFrenkelEntropy PlatypusInertiaResolvent
open PlatypusTraceExpVariational PlatypusFrenkelCommonLog
open scoped Kronecker ComplexOrder Topology
variable {α ι η : Type*} [Fintype α] [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η]

noncomputable def decodedMarginal (A : Matrix (ι × η) (ι × η) ℂ) : Matrix η η ℂ :=
  ∑ i : ι, A.submatrix (fun j => (i,j)) (fun j => (i,j))

omit [Fintype η] [DecidableEq ι] [DecidableEq η] in
theorem decodedMarginal_psd {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) :
    (decodedMarginal A).PosSemidef := by
  exact Matrix.posSemidef_sum _ (fun i _ => hA.submatrix (fun j : η => (i,j)))

omit [DecidableEq ι] [DecidableEq η] in
theorem decodedMarginal_trace (A : Matrix (ι × η) (ι × η) ℂ) :
    (decodedMarginal A).trace = A.trace := by
  unfold decodedMarginal
  rw [Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply]
  exact (Fintype.sum_prod_type (fun z : ι×η => A z z)).symm

omit [DecidableEq η] in
theorem decodedMarginal_trace_pair (A : Matrix (ι × η) (ι × η) ℂ) (H : Matrix η η ℂ) :
    (A * ((1 : Matrix ι ι ℂ) ⊗ₖ H)).trace = (decodedMarginal A * H).trace := by
  unfold decodedMarginal
  rw [Matrix.sum_mul,Matrix.trace_sum]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.submatrix_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i]
  · simp [kroneckerMap_apply]
  · intro f _ hf
    simp [kroneckerMap_apply,hf]
  · simp

omit [Fintype η] in
theorem rd_uniform_kronecker [Nonempty ι] (p : η → ℝ) :
    uniformCode (ι := ι) ⊗ₖ rd p =
      rd (fun i : ι × η => p i.2/(Fintype.card ι : ℝ)) := by
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h₁ : i=j <;> by_cases h₂ : a=b <;>
    simp [rd,kroneckerMap_apply,uniformCode,Matrix.smul_apply,h₁,h₂,div_eq_mul_inv,mul_comm]

omit [Fintype ι] [Fintype η] in
theorem rd_one_kronecker (p : η → ℝ) :
    (1 : Matrix ι ι ℂ) ⊗ₖ rd p = rd (fun i : ι × η => p i.2) := by
  ext i j
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  by_cases h₁ : i=j <;> by_cases h₂ : a=b <;>
    simp [rd,kroneckerMap_apply,h₁,h₂]

/-- All spectral functions on the product reference are computed without
diagonalizing the coded reference register. -/
theorem spectral_uniform_kronecker [Nonempty ι] {R : Matrix η η ℂ}
    (hR : R.IsHermitian) (hB : (uniformCode (ι := ι) ⊗ₖ R).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix hB f =
      (1 : Matrix ι ι ℂ) ⊗ₖ spectralMatrix hR (fun x => f (x/(Fintype.card ι:ℝ))) := by
  let U : Matrix η η ℂ := hR.eigenvectorUnitary
  let V : Matrix (ι × η) (ι × η) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ U
  let p (i : ι × η) := hR.eigenvalues i.2 / (Fintype.card ι : ℝ)
  have hu : Uᴴ*U=1 := star_left hR
  have hu' : U*Uᴴ=1 := star_right hR
  have hv : Vᴴ*V=1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu,one_mul,one_kronecker_one]
  have hv' : V*Vᴴ=1 := by
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hu',one_mul,one_kronecker_one]
  have hmat : uniformCode (ι := ι) ⊗ₖ R = V * rd p * Vᴴ := by
    have hr : R = U * rd hR.eigenvalues * Uᴴ := (spectralMatrix_id hR).symm.trans (form_eq hR id)
    unfold V p
    rw [← rd_uniform_kronecker,conjTranspose_kronecker,conjTranspose_one,
      ← mul_kronecker_mul,← mul_kronecker_mul,one_mul,mul_one,← hr]
  rw [spectral_of_form hB p f hmat hv hv', form_eq]
  have hvform : rd (f ∘ p) =
      (1 : Matrix ι ι ℂ) ⊗ₖ rd ((fun x => f (x/(Fintype.card ι:ℝ))) ∘ hR.eigenvalues) :=
    (rd_one_kronecker (ι := ι) ((fun x => f (x/(Fintype.card ι:ℝ))) ∘ hR.eigenvalues)).symm
  unfold V
  rw [hvform,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,← mul_kronecker_mul,one_mul,one_mul]

/-- Conditional entropy comparison for an arbitrary positive definite
reference marginal; no fullness of rank is required of A. -/
theorem relative_entropy_uniform_reference [Nonempty ι] {A : Matrix (ι × η) (ι × η) ℂ}
    (hA : A.IsHermitian) (hA1 : A.trace.re = 1) {R : Matrix η η ℂ} (hR : R.PosDef) :
    let hB := (uniformCode_pd (ι := ι)).kronecker hR
    entropyDifference A (uniformCode (ι := ι) ⊗ₖ R) hA hB.isHermitian =
      Real.log (Fintype.card ι : ℝ) - matEntropy hA -
        (decodedMarginal A * spectralMatrix hR.isHermitian Real.log).trace.re := by
  dsimp only
  have hM : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB := (uniformCode_pd (ι := ι)).kronecker hR
  have hD : (decodedMarginal A).trace.re = 1 := by rw [decodedMarginal_trace,hA1]
  have hn : ∑ i, spectralWeight (decodedMarginal A) hR.isHermitian i = 1 := by
    have h := trace_spectralMatrix (decodedMarginal A) hR.isHermitian (fun _ => 1)
    rw [spectralMatrix_const,Complex.ofReal_one,one_smul,mul_one,hD] at h
    simpa using h.symm
  unfold entropyDifference matEntropy
  rw [spectral_uniform_kronecker hR.isHermitian hB.isHermitian,decodedMarginal_trace_pair,
    trace_spectralMatrix]
  simp_rw [trace_spectralMatrix]
  simp_rw [Real.log_div (hR.eigenvalues_pos _).ne' hM.ne',sub_mul,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hn,mul_one]
  ring

noncomputable def smoothEigenvalue [Nonempty η] (t x : ℝ) : ℝ :=
  (1-t)*x+t/(Fintype.card η:ℝ)

noncomputable def smoothMarginal [Nonempty η] {R : Matrix η η ℂ} (hR : R.IsHermitian) (t : ℝ) :
    Matrix η η ℂ :=
  spectralMatrix hR (smoothEigenvalue (η := η) t)

theorem smoothMarginal_pd [Nonempty η] {R : Matrix η η ℂ} (hR : R.PosSemidef)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) : (smoothMarginal hR.isHermitian t).PosDef := by
  have hM : 0 < (Fintype.card η:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold smoothMarginal
  rw [form_eq, ← Matrix.star_eq_conjTranspose,
    (Unitary.isUnit_coe (U := hR.isHermitian.eigenvectorUnitary)).posDef_star_right_conjugate_iff]
  apply Matrix.PosDef.diagonal
  intro i
  apply Complex.zero_lt_real.mpr
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr ht.2) (hR.eigenvalues_nonneg i)) (div_pos ht.1 hM)

theorem smoothMarginal_trace [Nonempty η] {R : Matrix η η ℂ} (hR : R.IsHermitian)
    (hR1 : R.trace = 1) (t : ℝ) : (smoothMarginal hR t).trace = 1 := by
  have hM : (Fintype.card η:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero : Fintype.card η ≠ 0)
  unfold smoothMarginal
  rw [form_eq,trace_conjugation _ _ (star_left hR),rd,Matrix.trace_diagonal,← Complex.ofReal_sum]
  have hsum : ∑ i, hR.eigenvalues i = 1 := by
    have h := congrArg Complex.re (hR.trace_eq_sum_eigenvalues)
    simpa [hR1,Complex.re_sum] using h.symm
  simp only [Function.comp_apply,smoothEigenvalue,Finset.sum_add_distrib,← Finset.mul_sum,hsum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  have hm : (Fintype.card η:ℝ)*(t/(Fintype.card η:ℝ)) = t := by field_simp [hM]
  rw [hm,sub_add_cancel,Complex.ofReal_one]

theorem smoothMarginal_entropy_pair_tendsto [Nonempty η] {R : Matrix η η ℂ} (hR : R.PosSemidef) :
    Tendsto (fun t => ∑ i : η, hR.isHermitian.eigenvalues i *
      Real.log (smoothEigenvalue (η := η) t (hR.isHermitian.eigenvalues i)))
      (𝓝[>] (0:ℝ)) (𝓝 (-matEntropy hR.isHermitian)) := by
  unfold matEntropy
  rw [neg_neg,trace_spectralMatrix]
  simp_rw [spectralWeight_self_eq]
  simp_rw [mul_comm (Real.log _) (_ : ℝ)]
  apply tendsto_finsetSum
  intro i _
  let l := hR.isHermitian.eigenvalues i
  have hl : 0 ≤ l := hR.eigenvalues_nonneg i
  rcases eq_or_lt_of_le hl with H | H
  · change Tendsto (fun t => l*Real.log (smoothEigenvalue (η := η) t l))
      (𝓝[>] (0:ℝ)) (𝓝 (l*Real.log l))
    rw [← H]
    simp
  · have hc : Continuous (fun t => smoothEigenvalue (η := η) t l) := by
      unfold smoothEigenvalue
      fun_prop
    have ht : Tendsto (fun t => smoothEigenvalue (η := η) t l) (𝓝[>] (0:ℝ)) (𝓝 l) := by
      have h := (hc.continuousAt (x := 0)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      simpa [smoothEigenvalue] using h
    exact tendsto_const_nhds.mul ((Real.continuousAt_log H.ne').tendsto.comp ht)

#print axioms relative_entropy_uniform_reference
#print axioms smoothMarginal_trace
#print axioms smoothMarginal_entropy_pair_tendsto

/-- Vanishing regularization of the predecoder reference deals with
singular marginals, without ever requiring the decoder output reference
to be faithful. Both the Bell probability and the cross entropy are now
native finite matrices, not postulated entropy estimates. -/
theorem physical_Bell_conditional_bound [Nonempty ι] [Nonempty η]
    (K : α → Matrix ι η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) (hA1 : A.trace.re = 1)
    (hM : 1 < (Fintype.card ι : ℝ)) :
    let F := ((krausApply (liftedDecoder K) A)*bellEffect).trace.re
    let hR := decodedMarginal_psd hA
    let pre := matEntropy hR.isHermitian-matEntropy hA.isHermitian
    F ∈ Icc (0:ℝ) 1 ∧ bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      pre + Real.log (Fintype.card ι : ℝ) := by
  dsimp only
  let R := decodedMarginal A
  let hR := decodedMarginal_psd hA
  let K' := liftedDecoder (ι := ι) K
  let P := krausPull K' bellEffect
  let F := ((krausApply K' A)*bellEffect).trace.re
  have hP : PlatypusSpectralEffects.Effect P :=
    krausPull_effect K' (liftedDecoder_complete K hK) bellEffect_psd complement_bellEffect_psd
  have hFpair : PlatypusSpectralEffects.pairing A P = F := by
    rw [pairing_trace]
    exact congrArg Complex.re (krausPull_trace_pair K' A bellEffect)
  have hF0 := PlatypusHockeyScaling.pairing_psd_nonneg hA hP
  have hF1 := PlatypusHockeyScaling.pairing_psd_nonneg hA (PlatypusReverseProfile.effect_complement hP)
  rw [PlatypusReverseProfile.pairing_complement,hA1,hFpair] at hF1
  rw [hFpair] at hF0
  refine ⟨⟨hF0,sub_nonneg.mp hF1⟩,?_⟩
  have hR1re : R.trace.re = 1 := by rw [show R = decodedMarginal A from rfl,decodedMarginal_trace,hA1]
  have hR1im : R.trace.im = 0 := by
    rw [hR.isHermitian.trace_eq_sum_eigenvalues,Complex.im_sum]
    simp
  have hR1 : R.trace = 1 := Complex.ext (by simpa using hR1re) (by simpa using hR1im)
  let E (t : ℝ) := ∑ i : η, hR.isHermitian.eigenvalues i *
    Real.log (smoothEigenvalue (η := η) t (hR.isHermitian.eigenvalues i))
  let V (t : ℝ) := Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-E t
  have hlim : Tendsto V (𝓝[>] (0:ℝ))
      (𝓝 (Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-(-matEntropy hR.isHermitian))) :=
    tendsto_const_nhds.sub (smoothMarginal_entropy_pair_tendsto hR)
  have hb : bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
      Real.log (Fintype.card ι : ℝ)-matEntropy hA.isHermitian-(-matEntropy hR.isHermitian) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 from zero_lt_one)).filter_mono
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)] with t ht0 ht1
    have ht : t ∈ Ioc (0:ℝ) 1 := ⟨ht0,ht1.le⟩
    let Rt := smoothMarginal hR.isHermitian t
    have hRt : Rt.PosDef := smoothMarginal_pd hR ht
    have h := pulled_Bell_relative_entropy K hK hA hA1 Rt hRt (smoothMarginal_trace _ hR1 t) hM
    dsimp only at h
    rw [relative_entropy_uniform_reference hA.isHermitian hA1 hRt] at h
    have hweight : (R * spectralMatrix hRt.isHermitian Real.log).trace.re = E t := by
      have hcomp : spectralMatrix hRt.isHermitian Real.log =
          spectralMatrix hR.isHermitian (Real.log ∘ smoothEigenvalue (η := η) t) := spectral_comp hR.isHermitian (smoothEigenvalue (η := η) t) Real.log hRt.isHermitian
      rw [hcomp,trace_spectralMatrix]
      simp only [E,Function.comp_apply,spectralWeight_self_eq]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    exact h.trans_eq (by unfold V; rw [← hweight])
  change bernoulliRelEnt F ((Fintype.card ι : ℝ)^2)⁻¹ ≤
    matEntropy hR.isHermitian-matEntropy hA.isHermitian+Real.log (Fintype.card ι : ℝ)
  linarith only [hb]

#print axioms physical_Bell_conditional_bound

/-- Fully matrix-level finite block implication. The one remaining
channel-specific hypothesis is that this state's predecoder coherent
information is at most the optimized n-use channel budget. -/
theorem finite_matrix_code_converse [Nonempty ι] [Nonempty η]
    (K : α → Matrix ι η ℂ) (hK : (∑ a, (K a)ᴴ * K a) = 1)
    {A : Matrix (ι × η) (ι × η) ℂ} (hA : A.PosSemidef) (hA1 : A.trace.re = 1)
    {n : ℕ} {ε C : ℝ} (hε : ε ∈ Icc (0:ℝ) (1/2)) (hC : 0 ≤ C)
    (hfid : 1-ε ≤ ((krausApply (liftedDecoder K) A)*bellEffect).trace.re)
    (hpre : matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian ≤ (n:ℝ)*C) :
    (1-2*ε)*Real.log (Fintype.card ι : ℝ) ≤ (n:ℝ)*C + Real.binEntropy ε := by
  have hM : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  rcases eq_or_lt_of_le hM with hM1 | hM'
  · rw [← hM1,Real.log_one,mul_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hC)
      (Real.binEntropy_nonneg hε.1 (hε.2.trans (by norm_num)))
  · obtain ⟨hF,hBell⟩ := physical_Bell_conditional_bound K hK hA hA1 hM'
    exact finite_block_bell_converse hM hε hF hfid hC hpre le_rfl (fun _ => hBell)

#print axioms finite_matrix_code_converse
end HeterogeneousPlatypus.OperationalConverse
