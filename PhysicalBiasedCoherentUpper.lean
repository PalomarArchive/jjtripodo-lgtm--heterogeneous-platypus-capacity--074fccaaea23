module

public import PhysicalBiasedChannel
public import BiasedErasureEnsembleConverse
public import PlatypusReceiverEntropy
public import PlatBiasedCandidate

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusSectorAverage
open PlatypusPhysicalDecompose PlatypusPhysicalReceiver PlatypusNormalizedEnsemble
open PlatypusDiagonalFunctional PlatypusProductEntropy PlatypusDiagonalBound
open PlatypusTraceExpVariational PlatypusConcreteBudget
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 2800000

theorem weighted_env_ensemble_pairHet
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef)
    (H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ) :
    ((Matrix.submatrix (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ)
        environmentEquiv environmentEquiv) * H).trace.re =
      ∑ S, sectorMass ρ S * (normBlock ρ S * biasedSectorAverage p (S := S) H).trace.re := by
  rw [environment_decomposeHet p hp0 hp1, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp_rw [weightedLift_pairHet]
  apply Finset.sum_congr rfl
  intro S _
  rw [← compression_recover hρ S, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

noncomputable def realSpinHet (p : ι → ℝ) {S : Finset ι} (b : Spin S) : ℝ :=
  heterogeneousMass (fun i : S => fun x : Bool => if x then 1-p i else p i) b

omit [Fintype ι] [DecidableEq ι] in
theorem spinMass_realHet (p : ι → ℝ) {S : Finset ι} (b : Spin S) :
    spinMass p b = (realSpinHet p b : ℂ) := by
  unfold spinMass realSpinHet heterogeneousMass spinProb
  push_cast
  rfl

omit [Fintype ι] in
theorem realSpin_normalizesHet (p : ι → ℝ) (S : Finset ι) :
    ∑ b : Spin S, realSpinHet p b = 1 := by
  unfold realSpinHet
  apply heterogeneousMass_normalizes
  intro i
  simp

omit [Fintype ι] in
theorem realSpin_entropyHet (p : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (S : Finset ι) :
    probabilityEntropy (fun b : Spin S => realSpinHet p b) =
      ∑ i ∈ S, Real.binEntropy (p i) := by
  change probabilityEntropy (heterogeneousMass (fun i : S => fun x : Bool => if x then 1-p i else p i)) = _
  rw [heterogeneousMass_entropy]
  · rw [← Finset.sum_coe_sort S (fun i => Real.binEntropy (p i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [probabilityEntropy, Real.negMulLog]
    ring
  · intro i j
    cases j <;> simp [hp0, sub_pos.mpr (hp1 _)]
  · intro i
    simp

omit [Fintype ι] [DecidableEq ι] in
theorem realSpin_posHet (p : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {S : Finset ι} (b : Spin S) : 0 < realSpinHet p b := by
  unfold realSpinHet heterogeneousMass
  apply Finset.prod_pos
  intro i _
  dsimp only
  split
  · exact sub_pos.mpr (hp1 _)
  · exact hp0 _

omit [Fintype ι] in
theorem scaled_spin_entropyHet (p : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    (S : Finset ι) {m : ℝ} (hm : 0 ≤ m) :
    probabilityEntropy (fun b : Spin S => realSpinHet p b * m) =
      m * ((∑ i ∈ S, Real.binEntropy (p i)) - Real.log m) := by
  rcases hm.eq_or_lt with h | h
  · simp [← h,probabilityEntropy]
  · have hlog (b : Spin S) := Real.log_mul (realSpin_posHet p hp0 hp1 b).ne' h.ne'
    have h' := realSpin_entropyHet p hp0 hp1 S
    unfold probabilityEntropy at h' ⊢
    have hs : (∑ b : Spin S, realSpinHet p b * m * Real.log (realSpinHet p b * m)) =
      m * ((∑ b : Spin S, realSpinHet p b * Real.log (realSpinHet p b)) +
        (∑ b : Spin S, realSpinHet p b) * Real.log m) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [hlog]
      ring
    rw [hs, realSpin_normalizesHet, one_mul, ← h']
    ring

theorem receiver_entropy_upperHet
    (p : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1)
    {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    matEntropy (receiver_psdHet p hρ).isHermitian ≤
      ∑ S : Finset ι, sectorMass ρ S *
        ((∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) - Real.log (sectorMass ρ S)) := by
  let R : Matrix (ι → B) (ι → B) ℂ := receiverHet p ρ
  let Q := R.submatrix (outputEquiv (ι := ι)) outputEquiv
  have hQ : Q.PosSemidef := (receiver_psdHet p hρ).submatrix outputEquiv
  have hd : diagReal Q = fun z => realSpinHet p z.2 * sectorMass ρ z.1 := by
    funext z
    have h := congrFun (congrFun (receiver_diagonalHet p (fun i => (hp0 i).le)
      (fun i => (hp1 i).le) ρ) z) z
    change receiverHet p (inputPinch ρ) (outputEquiv z) (outputEquiv z) =
      diagonal (recvSectorMassHet p ρ) z z at h
    have ha := congrFun (congrFun (receiver_inputPinchHet p ρ) (outputEquiv z)) (outputEquiv z)
    rw [ha] at h
    rw [show outputPinch (receiverHet p ρ) (outputEquiv z) (outputEquiv z) =
      receiverHet p ρ (outputEquiv z) (outputEquiv z) from by simp [outputPinch], diagonal_apply_eq] at h
    change (receiverHet p ρ (outputEquiv z) (outputEquiv z)).re = _
    rw [h,recvSectorMassHet,spinMass_realHet,← compression_trace hρ,← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hs := entropy_le_diagonal hQ
  rw [hd,diagonal_entropy] at hs
  rw [Fintype.sum_sigma' (fun S (b : Spin (Finset.univ \ S)) =>
    realSpinHet p b * sectorMass ρ S * Real.log (realSpinHet p b * sectorMass ρ S)),
    ← Finset.sum_neg_distrib] at hs
  change matEntropy hQ.isHermitian ≤
    ∑ S : Finset ι, probabilityEntropy (fun b : Spin (Finset.univ \ S) =>
      realSpinHet p b * sectorMass ρ S) at hs
  simp_rw [scaled_spin_entropyHet p hp0 hp1 _ (sectorMass_nonneg hρ _)] at hs
  have he := entropy_reindex (receiver_psdHet p hρ).isHermitian outputEquiv hQ.isHermitian
  rwa [he] at hs

noncomputable def biasedCoherentNats (p : ι → ℝ)
    {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) : ℝ :=
  matEntropy (receiver_psdHet p hρ).isHermitian - matEntropy (environment_psdHet p hρ).isHermitian

theorem coherentNats_upperHet
    (p x : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hpos : ∀ i, 0 ≤ x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))
    (hopt : ∀ i u, u ∈ Set.Icc (0:ℝ) 1 →
      u + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 u ≤
      x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))
    {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (hρ1 : ρ.trace = 1) :
    biasedCoherentNats p hρ ≤
      Real.log (∏ i, (x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))) := by
  have hp0 (i : ι) : 0 < p i := (show (0:ℝ) < 1/2 by norm_num).trans_le (hp i).1
  have hp1 (i : ι) : p i < 1 := (hp i).2
  have hR := receiver_entropy_upperHet p hp0 hp1 hρ
  let Y : Matrix (ι → E) (ι → E) ℂ := environmentHet p ρ
  let Z := Y.submatrix (environmentEquiv (ι := ι)) environmentEquiv
  have hZ : Z.PosSemidef := (environment_psdHet p hρ).submatrix environmentEquiv
  have hZ1 : Z.trace.re = 1 := by
    change (Y.submatrix environmentEquiv environmentEquiv).trace.re = 1
    rw [trace_reindex]
    change (Matrix.trace (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ)).re = 1
    rw [environment_traceHet p (fun i => (hp0 i).le) (fun i => (hp1 i).le), hρ1, Complex.one_re]
  have hMass1 : ∑ S, sectorMass ρ S = 1 := by rw [sectorMass_sum,hρ1,Complex.one_re]
  have hNorm1 (S : Finset ι) : (normBlock ρ S).trace.re = 1 := by
    rw [normBlock_trace hρ S,Complex.one_re]
  have hC := biased_erasure_ensemble_converse p hp (sectorMass ρ) (sectorMass_nonneg hρ)
    hMass1 (normBlock ρ) (normBlock_psd hρ) hNorm1 hZ hZ1
    (weighted_env_ensemble_pairHet p (fun i => (hp0 i).le) (fun i => (hp1 i).le) hρ) x hx hpos hopt
  have he := entropy_reindex (environment_psdHet p hρ).isHermitian environmentEquiv hZ.isHermitian
  rw [he] at hC
  unfold biasedCoherentNats
  linarith only [hR,hC]

#print axioms weighted_env_ensemble_pairHet
#print axioms receiver_entropy_upperHet
#print axioms coherentNats_upperHet

omit [Fintype ι] [DecidableEq ι] in
theorem chosen_bias_optimizerHet (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Set.Ioo (p i) 1) ∧
      (∀ i, Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i) =
        x i*(1-x i)/(x i-p i)) ∧
      (∀ i, 0 < x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) ∧
      (∀ i u, u ∈ Set.Icc (0:ℝ) 1 →
        u + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 u ≤
        x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) := by
  have h (i : ι) := prescribed_clock_weight (hp i).1 (hp i).2
    (Real.exp_pos (Real.binEntropy (p i)))
  choose a ha hpa he using h
  let x i := scalarClockX (a i) 0
  have hx1 i := (scalarClockX_pos_lt_one (a i) 0).2
  have hx0 i := (scalarClockX_pos_lt_one (a i) 0).1
  have hstat i : Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i) =
    x i*(1-x i)/(x i-p i) := by
    rw [← he i]
    exact (biasedClock_endpoint_normalization (hpa i)).2.1
  refine ⟨x,fun i => ⟨hpa i,hx1 i⟩,hstat,?_ ,?_⟩
  · intro i
    rw [hstat]
    exact add_pos (hx0 i) (div_pos (mul_pos (hx0 i) (sub_pos.mpr (hx1 i))) (sub_pos.mpr (hpa i)))
  · intro i u hu
    rw [← he i]
    exact calibrated_clock_maximizes (hp i).1 (hpa i) hu.1 hu.2

#print axioms chosen_bias_optimizerHet

end HeterogeneousPlatypus