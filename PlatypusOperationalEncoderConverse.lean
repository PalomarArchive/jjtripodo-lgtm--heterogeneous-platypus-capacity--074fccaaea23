module

public import PlatypusOperationalPhysicalPureBranch
public import PhysicalBiasedClosedMaximum

@[expose] public section

/-! Actual finite Kraus encoder and decoder converse. The entanglement
fidelity is a squared Bell overlap, using the unconditioned channel.
A normalized positive-mass encoder outcome is used only as a witness
inside the proof, never as a postselected communication protocol. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Set
open PlatypusChannel PlatypusTraceExpVariational PlatypusSpectralEffects
open PlatypusHockeyScaling PlatypusReverseProfile PlatypusMatrixLogWeights
open scoped ComplexOrder
variable {ι κ γ α : Type*} [Fintype ι] [Fintype κ] [Fintype γ] [Fintype α]
    [DecidableEq ι] [DecidableEq κ] [Nonempty κ]

noncomputable def encoderMass (L : Matrix (ι → A) κ ℂ) : ℝ := (L*Lᴴ).trace.re

omit [DecidableEq κ] [Nonempty κ] in
theorem encoderMass_nonneg (L : Matrix (ι → A) κ ℂ) : 0 ≤ encoderMass L :=
  (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose L).trace_nonneg).1

omit [Nonempty κ] in
theorem encoderMass_sum (L : γ → Matrix (ι → A) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1) :
    ∑ a, encoderMass (L a) = (Fintype.card κ:ℝ) := by
  unfold encoderMass
  simp_rw [Matrix.trace_mul_comm (L _) (L _)ᴴ]
  rw [← Complex.re_sum, ← Matrix.trace_sum,hL,Matrix.trace_one]
  norm_cast

omit [DecidableEq κ] [Nonempty κ] in
theorem encoder_gram_trace_real (L : Matrix (ι → A) κ ℂ) :
    (L*Lᴴ).trace = (encoderMass L : ℂ) := by
  apply Complex.ext
  · rfl
  · rw [(posSemidef_self_mul_conjTranspose L).isHermitian.trace_eq_sum_eigenvalues,Complex.im_sum]
    simp

omit [DecidableEq κ] [Nonempty κ] [Fintype κ] in
theorem purePredecoderState_real_scale (p : ι → ℝ) (L : Matrix (ι → A) κ ℂ) (s : ℝ) :
    purePredecoderState p ((s:ℂ) • L) = ((s*s:ℝ):ℂ) • purePredecoderState p L := by
  have h : regroupedPureWord p ((s:ℂ) • L) = (s:ℂ) • regroupedPureWord p L := by
    ext rb e
    simp [regroupedPureWord,physicalPureWord,Matrix.mul_smul,Matrix.smul_apply]
  unfold purePredecoderState
  rw [h,conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.ofReal_mul]

omit [DecidableEq κ] [Nonempty κ] in
theorem normalizeEncoder_gram_trace (L : Matrix (ι → A) κ ℂ) (ht : 0 < encoderMass L) :
    let ψ := (((Real.sqrt (encoderMass L))⁻¹ : ℝ) : ℂ) • L
    (ψ*ψᴴ).trace = 1 := by
  let s := (Real.sqrt (encoderMass L))⁻¹
  have hs : s*s = (encoderMass L)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht.le]
  change (((s:ℂ) • L) * ((s:ℂ) • L)ᴴ).trace = 1
  rw [conjTranspose_smul]
  simp only [Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,← Complex.ofReal_mul,hs,encoder_gram_trace_real,Complex.ofReal_inv]
  exact inv_mul_cancel₀ (show (encoderMass L : ℂ) ≠ 0 by exact_mod_cast ht.ne')

/-- With M code dimensions, applying each encoder Kraus operator to
half of the normalized Bell vector gives the corresponding pure amplitude
matrix divided by sqrt(M). This definition expands the resulting mixture
directly in the native Stinespring coordinates. -/
noncomputable def encoderPredecoderMixture (p : ι → ℝ) (L : γ → Matrix (ι → A) κ ℂ) :
    Matrix (κ × (ι → B)) (κ × (ι → B)) ℂ :=
  (((Fintype.card κ : ℂ)⁻¹) • ∑ a, purePredecoderState p (L a))

noncomputable def physicalBellCodeFidelity (p : ι → ℝ) (L : γ → Matrix (ι → A) κ ℂ)
    (D : α → Matrix κ (ι → B) ℂ) : ℝ :=
  (krausApply (liftedDecoder D) (encoderPredecoderMixture p L)*bellEffect).trace.re

theorem choose_normalized_encoder_branch
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (L : γ → Matrix (ι → A) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1)
    (D : α → Matrix κ (ι → B) ℂ) (hD : (∑ a, (D a)ᴴ*D a)=1) :
    ∃ ψ : Matrix (ι → A) κ ℂ, (ψ*ψᴴ).trace = 1 ∧
      physicalBellCodeFidelity p L D ≤
        (krausApply (liftedDecoder D) (purePredecoderState p ψ)*bellEffect).trace.re := by
  let P := krausPull (liftedDecoder D) bellEffect
  let t a := encoderMass (L a)
  let G a := pairing (purePredecoderState p (L a)) P
  let M := (Fintype.card κ:ℝ)
  let w a := t a/M
  let f a := G a/t a
  have hM : 0 < M := by unfold M; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  have ht (a : γ) : 0 ≤ t a := encoderMass_nonneg _
  have hw0 (a : γ) : 0 ≤ w a := div_nonneg (ht a) hM.le
  have hw1 : ∑ a, w a = 1 := by
    change (∑ a, t a/M) = 1
    rw [← Finset.sum_div,show (∑ a, t a)=M from encoderMass_sum L hL,div_self hM.ne']
  have hP : Effect P := krausPull_effect _ (liftedDecoder_complete D hD)
    bellEffect_psd complement_bellEffect_psd
  have hscale (a : γ) : w a*f a = G a/M := by
    by_cases H : 0 < t a
    · unfold w f
      field_simp [hM.ne',H.ne']
    · have hs : t a = 0 := le_antisymm (le_of_not_gt H) (ht a)
      have hApsd := purePredecoderState_psd p (L a)
      have hlo := pairing_psd_nonneg hApsd hP
      have hhi := pairing_psd_nonneg hApsd (effect_complement hP)
      rw [pairing_complement,purePredecoderState_trace p hp] at hhi
      change 0 ≤ G a at hlo
      change 0 ≤ t a - G a at hhi
      have hG : G a = 0 := by linarith only [hlo,hhi,hs]
      simp [w,f,hs,hG]
  have hsum : physicalBellCodeFidelity p L D = ∑ a, w a*f a := by
    unfold physicalBellCodeFidelity encoderPredecoderMixture
    rw [← krausPull_trace_pair, ← pairing_trace]
    have hr : ((Fintype.card κ : ℂ)⁻¹) = ((M⁻¹:ℝ):ℂ) := by simp [M]
    rw [hr,pairing_real_smul,pairing_trace,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
    simp_rw [hscale,div_eq_mul_inv]
    change M⁻¹ * (∑ i, G i) = ∑ i, G i*M⁻¹
    rw [← Finset.sum_mul,mul_comm]
  obtain ⟨a,ha,hf⟩ := choose_positive_fidelity_branch w f hw0 hw1 hsum.le
  have ht0 : 0 < t a := by
    by_contra! H
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg H hM.le)) ha
  let s := (Real.sqrt (t a))⁻¹
  let ψ : Matrix (ι → A) κ ℂ := (s:ℂ) • L a
  have hs : s*s = (t a)⁻¹ := by
    unfold s
    rw [← _root_.mul_inv_rev, Real.mul_self_sqrt ht0.le]
  refine ⟨ψ,normalizeEncoder_gram_trace (L a) ht0,hf.trans_eq ?_⟩
  rw [← krausPull_trace_pair, ← pairing_trace]
  change f a = pairing (purePredecoderState p ((s:ℂ) • L a)) P
  rw [purePredecoderState_real_scale,pairing_real_smul,hs]
  unfold f G
  rw [div_eq_mul_inv,mul_comm]

/-- Finite-block upper bound for an actual all-bias channel with an
arbitrary finite Kraus encoder and decoder. No entropy or operational
assumption is left at this interface beyond Kraus completeness and the
displayed entanglement-fidelity target. -/
theorem physical_all_bias_finite_weak_converse
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (L : γ → Matrix (ι → A) κ ℂ) (hL : (∑ a, (L a)ᴴ*L a)=1)
    (D : α → Matrix κ (ι → B) ℂ) (hD : (∑ a, (D a)ᴴ*D a)=1)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) (1/2)) (hfid : 1-ε ≤ physicalBellCodeFidelity p L D) :
    (1-2*ε)*Real.log (Fintype.card κ : ℝ) ≤
      (∑ i, Real.log (scalarCapacityValue (normalizeBiasHet p i))) + Real.binEntropy ε := by
  obtain ⟨ψ,hψ,hf⟩ := choose_normalized_encoder_branch p hp L hL D hD
  let A := purePredecoderState p ψ
  have hA := purePredecoderState_psd p ψ
  have hA1 : A.trace.re = 1 := by
    change (purePredecoderState p ψ).trace.re = 1
    rw [purePredecoderState_trace p hp,hψ, Complex.one_re]
  let C := ∑ i, Real.log (scalarCapacityValue (normalizeBiasHet p i))
  have hC : 0 ≤ C := by
    apply Finset.sum_nonneg
    intro i _
    have hi := normalizeBiasHet_range_closed p hp i
    have hb := (scalarCapacityValue_squeeze hi.1 hi.2).1
    exact Real.log_nonneg (by linarith [hi.1])
  have hpre : matEntropy (decodedMarginal_psd hA).isHermitian-matEntropy hA.isHermitian ≤ C := by
    rw [purePredecoderState_coherent_input]
    let ρ : BiasedDensity ι := ⟨ψ*ψᴴ,posSemidef_self_mul_conjTranspose ψ,hψ⟩
    exact (weighted_physical_coherent_nats_maximum_all_closed p hp).2 (Set.mem_range_self ρ)
  have : Nonempty (ι → B) := ⟨fun _ => 0⟩
  have h := finite_matrix_code_converse D hD hA hA1 (n := 1) hε hC (hfid.trans hf)
    (by simpa only [Nat.cast_one,one_mul] using hpre)
  simpa only [Nat.cast_one,one_mul] using h

#print axioms choose_normalized_encoder_branch
#print axioms physical_all_bias_finite_weak_converse

/-- Weak operational converse for a sequence of finite Kraus codes on
the homogeneous all-parameter channel, in nats per use. The code and
Kraus-index dimensions can vary freely with the block length. The
limiting-rate hypothesis is the usual one allowing every positive
rate slack; this theorem does not assert the direct coding theorem. -/
theorem physical_homogeneous_operational_weak_converse
    (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (K G J : ℕ → Type*)
    [∀ n, Fintype (K n)] [∀ n, Fintype (G n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (K n)] [∀ n, Nonempty (K n)]
    (L : ∀ n, G n → Matrix (Fin n → A) (K n) ℂ)
    (D : ∀ n, J n → Matrix (K n) (Fin n → B) ℂ)
    (hL : ∀ n, (∑ a, (L n a)ᴴ*L n a)=1)
    (hD : ∀ n, (∑ a, (D n a)ᴴ*D n a)=1)
    (ε : ℕ → ℝ) (r : ℝ)
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hF : ∀ᶠ n in Filter.atTop, ε n ∈ Set.Icc (0:ℝ) (1/2) ∧
      1-ε n ≤ physicalBellCodeFidelity (fun _ : Fin n => p) (L n) (D n))
    (hr : ∀ s > 0, ∀ᶠ n in Filter.atTop,
      r-s ≤ Real.log (Fintype.card (K n):ℝ)/(n:ℝ)) :
    r ≤ Real.log (scalarCapacityValue (max p (1-p))) := by
  apply le_of_forall_pos_le_add
  intro s hs
  have hi : Filter.Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ n in Filter.atTop, 0 < n ∧ ε n ∈ Set.Icc (0:ℝ) (1/2) ∧
      r-s ≤ Real.log (Fintype.card (K n):ℝ)/(n:ℝ) ∧
      (1-2*ε n)*Real.log (Fintype.card (K n):ℝ) ≤ (n:ℝ)*
          Real.log (scalarCapacityValue (max p (1-p)))+Real.binEntropy (ε n) := by
    filter_upwards [Filter.eventually_gt_atTop (0:ℕ),hF,hr s hs] with n hn hFn hrn
    obtain ⟨hεn,hfid⟩ := hFn
    refine ⟨hn,hεn,hrn,?_⟩
    have h := physical_all_bias_finite_weak_converse (fun _ : Fin n => p) (fun _ => hp)
      (L n) (hL n) (D n) (hD n) hεn hfid
    have hnrm (i : Fin n) : normalizeBiasHet (fun _ : Fin n => p) i = max p (1-p) := by
      unfold normalizeBiasHet paramFlipHet
      by_cases H : p < 1/2
      · simp only [H,decide_true,ite_true,max_eq_right (by linarith : p ≤ 1-p)]
      · simp only [H,decide_false,Bool.false_eq_true,ite_false,max_eq_left (by linarith [le_of_not_gt H] : 1-p ≤ p)]
    simp_rw [hnrm] at h
    simpa only [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  have hh := weak_converse_of_block_bounds hε hi hb
  linarith only [hh]

#print axioms physical_homogeneous_operational_weak_converse
end HeterogeneousPlatypus.OperationalConverse
