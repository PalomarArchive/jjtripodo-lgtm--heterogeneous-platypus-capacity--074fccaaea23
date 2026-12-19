module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PhysicalBiasedClosedMaximum
public import PlatypusSectorConverse

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset
open scoped ComplexOrder
open PlatypusSectorAverage PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusSmoothEnvironment PlatypusOptimizerSpectrum
open PlatypusSectorConverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem arbitrary_weight_erasure_ensemble_converse
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (m : Finset ι → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1)
    {η : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ}
    (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ,
      (η*H).trace.re = ∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hpos : ∀ i, 0 ≤ x i + d i*beadPower (p i) 1 (x i))
    (hopt : ∀ i u, u ∈ Set.Icc (0:ℝ) 1 →
      u + d i*beadPower (p i) 1 u ≤
      x i + d i*beadPower (p i) 1 (x i)) :
    (∑ S : Finset ι, m S*((∑ i ∈ Finset.univ \ S, Real.log (d i)) - Real.log (m S))) -
      matEntropy hη.isHermitian ≤
      Real.log (∏ i, (x i + d i*beadPower (p i) 1 (x i))) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨H,hH,hHtr,hSmooth⟩ := matrix_smooth_witness hη hη1 hδ
  rw [hpair H] at hSmooth
  let a (S : Finset ι) := (∑ i ∈ Finset.univ \ S, Real.log (d i)) +
    maxEigHet (biasedSectorAverage_herm p (S := S) hH)
  have hsum := finite_logsum m a hm hm1
  have hbound : (∑ S : Finset ι, m S*((∑ i ∈ Finset.univ \ S, Real.log (d i)) - Real.log (m S))) +
      (∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re) ≤
        ∑ S, m S*(a S-Real.log (m S)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have h := mul_le_mul_of_nonneg_left
      (trace_energy_le_max (hω S) (hω1 S) (biasedSectorAverage_herm p (S := S) hH)) (hm S)
    change m S * (ω S * biasedSectorAverage p (S := S) H).trace.re ≤
      m S*maxEigHet (biasedSectorAverage_herm p (S := S) hH) at h
    unfold a
    linarith only [h]
  obtain ⟨y,hy,hyopt,hybound⟩ := heterogeneous_weighted_matrix_tensor_bound p d hH hp
    hd
  rw [hHtr,one_mul] at hybound
  have he : (∑ S : Finset ι, Real.exp (a S)) =
      ∑ S : Finset ι, (∏ i ∈ Finset.univ \ S, d i) *
        Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH)) := by
    apply Finset.sum_congr rfl
    intro S _
    unfold a
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => Real.exp_log (hd i))
  have hprod : (∏ i, (y i + d i * beadPower (p i) 1 (y i))) ≤
      ∏ i, (x i + d i * beadPower (p i) 1 (x i)) := by
    apply Finset.prod_le_prod₀
    · intro i _
      have h := hyopt i (x i) (hx i)
      exact (hpos i).trans h
    · intro i _
      exact hopt i (y i) ⟨(le_trans (by norm_num) (hp i).1).trans (hy i).1.le,(hy i).2.le⟩
  have hz : 0 < ∑ S : Finset ι, Real.exp (a S) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hf := Real.log_le_log hz ((he.trans_le hybound).trans hprod)
  linarith only [hSmooth,hbound,hsum,hf]

#print axioms arbitrary_weight_erasure_ensemble_converse
end HeterogeneousPlatypus
namespace HeterogeneousPlatypus
open Matrix Finset Set Filter PlatypusSectorAverage PlatypusTraceExpVariational
open PlatypusConcreteBudget PlatypusProductEntropy PlatypusDiagonalFunctional
open scoped ComplexOrder Topology Kronecker
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def alignmentSubsetEquiv : (ι → Bool) ≃ Finset ι where
  toFun b := Finset.univ.filter fun i => b i = true
  invFun S i := decide (i ∈ S)
  left_inv := by
    intro b
    funext i
    change (decide (i ∈ Finset.univ.filter (fun j => b j = true))) = b i
    cases h : b i <;> simp [h]
  right_inv := by
    intro S
    ext i
    simp

noncomputable def alignmentLocalMass (m : ℝ) (b : Bool) : ℝ :=
  if b then m else 1-m

noncomputable def alignmentSectorMass (m : ι → ℝ) (S : Finset ι) : ℝ :=
  ∏ i, alignmentLocalMass (m i) (decide (i ∈ S))

theorem alignmentSectorMass_product (m : ι → ℝ) (S : Finset ι) :
    alignmentSectorMass m S = (∏ i ∈ S, m i) * ∏ i ∈ Finset.univ \ S, (1-m i) := by
  unfold alignmentSectorMass
  calc
    (∏ i, alignmentLocalMass (m i) (decide (i ∈ S))) =
        (∏ i ∈ Finset.univ \ S, alignmentLocalMass (m i) (decide (i ∈ S))) *
          ∏ i ∈ S, alignmentLocalMass (m i) (decide (i ∈ S)) :=
      (Finset.prod_sdiff (Finset.subset_univ S)).symm
    _ = _ := by
      rw [mul_comm]
      congr 1
      · exact Finset.prod_congr rfl (fun i hi => by simp [alignmentLocalMass, hi])
      · exact Finset.prod_congr rfl (fun i hi => by simp [alignmentLocalMass, (Finset.mem_sdiff.mp hi).2])

theorem alignmentMass_reindex (m : ι → ℝ) (b : ι → Bool) :
    alignmentSectorMass m (alignmentSubsetEquiv b) =
      heterogeneousMass (fun i => alignmentLocalMass (m i)) b := by
  change (∏ i, alignmentLocalMass (m i) (alignmentSubsetEquiv.symm (alignmentSubsetEquiv b) i)) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentLocalMass_normalizes (u : ℝ) : ∑ b : Bool, alignmentLocalMass u b = 1 := by
  simp [alignmentLocalMass]

theorem alignmentMass_nonneg (m : ι → ℝ) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (S : Finset ι) : 0 ≤ alignmentSectorMass m S := by
  unfold alignmentSectorMass
  apply Finset.prod_nonneg
  intro i _
  unfold alignmentLocalMass
  split
  · exact (hm i).1
  · exact sub_nonneg.mpr (hm i).2

theorem alignmentMass_sum (m : ι → ℝ) : ∑ S : Finset ι, alignmentSectorMass m S = 1 := by
  rw [← Fintype.sum_equiv alignmentSubsetEquiv _ (alignmentSectorMass m)]
  · exact heterogeneousMass_normalizes (fun i => alignmentLocalMass (m i))
      (fun i => alignmentLocalMass_normalizes (m i))
  · intro b
    rw [alignmentMass_reindex]

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentLocalMass_entropy (m : ℝ) :
    probabilityEntropy (alignmentLocalMass m) = Real.binEntropy m := by
  unfold probabilityEntropy
  rw [Fintype.sum_bool, Real.binEntropy, Real.log_inv, Real.log_inv]
  simp only [alignmentLocalMass, Bool.false_eq_true, ite_false, ite_true]
  ring

theorem alignmentMass_entropy (m : ι → ℝ) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1) :
    probabilityEntropy (alignmentSectorMass m) = ∑ i, Real.binEntropy (m i) := by
  have h := heterogeneousMass_entropy_nonnegative
    (fun i => alignmentLocalMass (m i))
    (fun i b => by cases b <;> simp [alignmentLocalMass, (hm i).1, (hm i).2])
    (fun i => alignmentLocalMass_normalizes (m i))
  simp_rw [alignmentLocalMass_entropy] at h
  convert h using 1
  unfold probabilityEntropy
  congr 1
  exact Fintype.sum_equiv alignmentSubsetEquiv.symm _ _ (fun S => by
    have hh := alignmentMass_reindex m (alignmentSubsetEquiv.symm S)
    rw [Equiv.apply_symm_apply] at hh
    simp only [hh])

theorem alignmentMass_inactive (m : ι → ℝ) (a : ι → ℝ) :
    (∑ S : Finset ι, alignmentSectorMass m S * (∑ i ∈ Finset.univ \ S, a i)) =
      ∑ i, (1-m i) * a i := by
  have haux (b : ι → Bool) :
      (∑ i ∈ Finset.univ \ alignmentSubsetEquiv b, a i) =
        ∑ i, if b i then 0 else a i := by
    rw [show Finset.univ \ alignmentSubsetEquiv b = Finset.univ.filter (fun i => ¬ b i = true) by
      ext i; simp [alignmentSubsetEquiv]]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases b i <;> simp
  have he := Fintype.sum_equiv alignmentSubsetEquiv
    (fun b => heterogeneousMass (fun i => alignmentLocalMass (m i)) b * ∑ i, if b i then 0 else a i)
    (fun S => alignmentSectorMass m S * (∑ i ∈ Finset.univ \ S, a i))
    (fun b => by rw [alignmentMass_reindex,haux])
  rw [← he]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [heterogeneousMass_coordinate_summation (fun i => alignmentLocalMass (m i))
    (fun b : Bool => if b then 0 else a i) (fun i => alignmentLocalMass_normalizes (m i)) i]
  simp [alignmentLocalMass]

omit [Fintype ι] [DecidableEq ι] in
theorem alignment_site_calibration {p m : ℝ} (hp : p ∈ Ico (1/2:ℝ) 1) (hm : m ∈ Ioo (0:ℝ) 1) :
    let x := p+(1-p)*m
    ∃ d > 0, 0 < x+d*beadPower p 1 x ∧
      (∀ u ∈ Icc (0:ℝ) 1, u+d*beadPower p 1 u ≤ x+d*beadPower p 1 x) ∧
      Real.binEntropy m + (1-m)*Real.log d - Real.log (x+d*beadPower p 1 x) = Real.binEntropy x := by
  dsimp only
  let x := p+(1-p)*m
  have h1p := sub_pos.mpr hp.2
  have hxp : 0 < x-p := by simpa [x] using mul_pos h1p hm.1
  have hpx := sub_pos.mp hxp
  have hx0 : 0 < x := (show (0:ℝ) < 1/2 by norm_num).trans ((hp.1).trans_lt hpx)
  have hm0 := hm.1
  have h1m := sub_pos.mpr hm.2
  have h1x_eq : 1-x = (1-p)*(1-m) := by unfold x; ring
  have h1x : 0 < 1-x := h1x_eq ▸ mul_pos h1p h1m
  have hx1 := sub_pos.mp h1x
  obtain ⟨a,_,ha⟩ := scalar_entry_clock (hp.1.trans_lt hpx) hx1
  let d := endpointW p a
  let b := beadPower p 1 x
  let C := x+d*b
  have hpa : p < scalarClockX a 0 := ha.symm ▸ hpx
  have hdb := (biasedClock_endpoint_normalization hpa).2.1
  change d * beadPower p 1 (scalarClockX a 0) = _ at hdb
  rw [ha] at hdb
  have hd := (biasedClock_endpoint_normalization hpa).2.2
  change 0 < d at hd
  have hb0 : 0 < b := by unfold b; rw [beadPower_eq_exp hx0 h1x]; positivity
  have hC0 : 0 < C := add_pos hx0 (mul_pos hd hb0)
  refine ⟨d,hd,hC0,?_,?_⟩
  · intro u hu
    have h := calibrated_clock_maximizes hp.1 hpa hu.1 hu.2
    dsimp only at h
    rwa [ha] at h
  change Real.binEntropy m + (1-m)*Real.log d-Real.log C = Real.binEntropy x
  have hmc : m*C = x := by
    unfold C b
    rw [hdb, h1x_eq, show x-p = (1-p)*m by unfold x; ring]
    field_simp [h1p.ne',hm0.ne']
    ring
  have h1mc : (1-m)*C = d*b := by
    have h : C = x+d*b := rfl
    linarith only [h,hmc]
  have hlogm : Real.log m = Real.log x - Real.log C := by
    rw [← hmc, Real.log_mul hm0.ne' hC0.ne']; ring
  have hlog1m : Real.log (1-m) = Real.log d+Real.log b - Real.log C := by
    rw [← Real.log_mul hd.ne' hb0.ne', ← h1mc, Real.log_mul h1m.ne' hC0.ne']; ring
  have hb_log : Real.log b = logBead p x := by
    unfold b
    rw [beadPower_eq_exp hx0 h1x, one_mul, Real.log_exp]
  have hxE : -Real.binEntropy x = m*Real.log x+(1-m)*Real.log b := by
    rw [hb_log, Real.binEntropy,Real.log_inv,Real.log_inv]
    unfold logBead x
    ring
  conv_lhs => rw [Real.binEntropy]
  rw [Real.log_inv, Real.log_inv, hlogm,hlog1m,← neg_neg (Real.binEntropy x),hxE]
  ring

#print axioms alignment_site_calibration
#print axioms alignmentMass_entropy
#print axioms alignmentMass_inactive
end HeterogeneousPlatypus

namespace HeterogeneousPlatypus
open Matrix Finset Set Filter PlatypusSectorAverage PlatypusTraceExpVariational
open PlatypusConcreteBudget PlatypusProductEntropy PlatypusDiagonalFunctional
open scoped ComplexOrder Topology Kronecker
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem weightedLift_psd_alignment (p : ι → ℝ) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    (S : Finset ι) {ω : Matrix (Spin S) (Spin S) ℂ} (hω : ω.PosSemidef) :
    (weightedLiftHet p (Finset.subset_univ S) ω).PosSemidef := by
  let Q : Matrix (Spin (Finset.univ \ S)) (Spin (Finset.univ \ S)) ℂ :=
    Matrix.diagonal (spinMass p)
  have hQ : Q.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro b
    rw [spinMass_realHet]
    have hb : 0 ≤ realSpinHet p b := by
      unfold realSpinHet heterogeneousMass
      apply Finset.prod_nonneg
      intro i _
      change 0 ≤ (if b i then 1-p i else p i)
      split
      · exact sub_nonneg.mpr (hp i).2
      · exact (hp i).1
    change (0:ℂ) ≤ (realSpinHet p b : ℂ)
    exact_mod_cast hb
  have he : (ω ⊗ₖ Q) = Matrix.blockDiagonal (fun k : Spin (Finset.univ \ S) => spinMass p k • ω) := by
    ext a b
    rcases a with ⟨a,c⟩
    rcases b with ⟨b,d⟩
    by_cases h : c=d
    · subst d
      simp [Q, Matrix.blockDiagonal_apply, mul_comm]
    · simp [Q, h, Matrix.blockDiagonal_apply]
  unfold weightedLiftHet
  rw [← he]
  exact (hω.kronecker hQ).submatrix _

omit [Fintype ι] in
theorem weightedLift_trace_alignment (p : ι → ℝ) {S U : Finset ι} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) : (weightedLiftHet p hs ω).trace = ω.trace := by
  unfold weightedLiftHet
  rw [trace_reindex, Matrix.trace_blockDiagonal]
  simp only [Matrix.trace_smul, smul_eq_mul, ← Finset.sum_mul, spinMass_realHet, ← Complex.ofReal_sum,
    realSpin_normalizesHet, Complex.ofReal_one, one_mul]

noncomputable def alignmentMixture (p m : ι → ℝ) (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ) :
    Matrix (Spin (Finset.univ : Finset ι)) (Spin (Finset.univ : Finset ι)) ℂ :=
  ∑ S : Finset ι, (alignmentSectorMass m S : ℂ) • weightedLiftHet p (Finset.subset_univ S : S ⊆ (Finset.univ : Finset ι)) (ω S)

theorem alignmentMixture_psd (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) : (alignmentMixture p m ω).PosSemidef := by
  apply Matrix.posSemidef_sum _
  intro S _
  exact (weightedLift_psd_alignment p hp S (hω S)).smul
    (by exact_mod_cast alignmentMass_nonneg m hm S)

theorem alignmentMixture_trace (p m : ι → ℝ) (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).trace = 1) : (alignmentMixture p m ω).trace = 1 := by
  unfold alignmentMixture
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, weightedLift_trace_alignment, hω, mul_one,
    ← Complex.ofReal_sum, alignmentMass_sum, Complex.ofReal_one]

theorem alignmentMixture_pair (p m : ι → ℝ) (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ) :
    ((alignmentMixture p m ω)*H).trace.re =
      ∑ S, alignmentSectorMass m S * (ω S * biasedSectorAverage p (S := S) H).trace.re := by
  unfold alignmentMixture
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, weightedLift_pairHet]

/-- Product-law entropy alignment in the ordered eigenbasis, with interior site parameters. -/
theorem independent_product_entropy_alignment_interior
    (p m : ι → ℝ) (hp : ∀ i, p i ∈ Ico (1/2:ℝ) 1) (hm : ∀ i, m i ∈ Ioo (0:ℝ) 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1) :
    (∑ i, Real.binEntropy (p i+(1-p i)*m i)) ≤
      matEntropy (alignmentMixture_psd p m (fun i => ⟨by linarith [(hp i).1], (hp i).2.le⟩)
        (fun i => ⟨(hm i).1.le,(hm i).2.le⟩) ω hω).isHermitian := by
  let x i := p i+(1-p i)*m i
  have hp' (i : ι) : p i ∈ Icc (0:ℝ) 1 := ⟨by linarith [(hp i).1], (hp i).2.le⟩
  have hm' (i : ι) : m i ∈ Icc (0:ℝ) 1 := ⟨(hm i).1.le,(hm i).2.le⟩
  have hx (i : ι) : x i ∈ Icc (0:ℝ) 1 := by
    have h1 := mul_nonneg (sub_nonneg.mpr (hp' i).2) (hm' i).1
    have h2 := mul_nonneg (sub_nonneg.mpr (hp' i).2) (sub_nonneg.mpr (hm' i).2)
    exact ⟨by dsimp [x]; linarith [(hp' i).1], by dsimp [x]; nlinarith only [h2]⟩
  have he (i : ι) := alignment_site_calibration (hp i) (hm i)
  dsimp only at he
  choose d hd hC hopt hscalar using he
  have hZ := alignmentMixture_psd p m hp' hm' ω hω
  have hZ1 : (alignmentMixture p m ω).trace.re = 1 := by
    rw [alignmentMixture_trace p m ω hω1,Complex.one_re]
  have hω1' (S : Finset ι) : (ω S).trace.re = 1 := by rw [hω1, Complex.one_re]
  have h := arbitrary_weight_erasure_ensemble_converse p hp d hd
    (alignmentSectorMass m) (alignmentMass_nonneg m hm') (alignmentMass_sum m) ω hω hω1' hZ hZ1
      (alignmentMixture_pair p m ω) x hx (fun i => (hC i).le) hopt
  have ha : (∑ S : Finset ι, alignmentSectorMass m S *
        ((∑ i ∈ Finset.univ \ S, Real.log (d i)) - Real.log (alignmentSectorMass m S))) =
      (∑ i, Real.binEntropy (m i)) + ∑ i, (1-m i)*Real.log (d i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, alignmentMass_inactive]
    have he := alignmentMass_entropy m hm'
    unfold probabilityEntropy at he
    linarith only [he]
  rw [ha, Real.log_prod (fun i _ => (hC i).ne')] at h
  have hs := congrArg (fun f : ι → ℝ => ∑ i, f i) (funext hscalar)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs
  linarith only [h,hs]

#print axioms weightedLift_psd_alignment
#print axioms alignmentMixture_trace
#print axioms independent_product_entropy_alignment_interior
end HeterogeneousPlatypus

namespace HeterogeneousPlatypus
open Matrix Finset Set Filter PlatypusSectorAverage PlatypusTraceExpVariational
open PlatypusConcreteBudget PlatypusProductEntropy PlatypusDiagonalFunctional
open scoped ComplexOrder Topology Kronecker
set_option maxHeartbeats 1500000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def alignmentSpinPi : Spin (Finset.univ : Finset ι) ≃ (ι → Bool) where
  toFun e i := e ⟨i,Finset.mem_univ _⟩
  invFun v i := v i.1
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype ι] in
def alignmentZeroSpin (S : Finset ι) : Spin S := fun _ => false

omit [Fintype ι] in
noncomputable def alignmentChosenProjector (S : Finset ι) : Matrix (Spin S) (Spin S) ℂ := by
  classical
  exact Matrix.diagonal (fun b => if b = alignmentZeroSpin S then 1 else 0)

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentChosenProjector_psd (S : Finset ι) : (alignmentChosenProjector S).PosSemidef := by
  classical
  apply Matrix.PosSemidef.diagonal
  intro b
  change (0:ℂ) ≤ if b = alignmentZeroSpin S then 1 else 0
  split <;> norm_num

omit [Fintype ι] in
theorem alignmentChosenProjector_trace (S : Finset ι) : (alignmentChosenProjector S).trace = 1 := by
  classical
  unfold alignmentChosenProjector
  rw [Matrix.trace_diagonal,Finset.sum_eq_single (alignmentZeroSpin S)]
  · simp
  · intro v _ hv
    exact ite_eq_right hv
  · simp

omit [DecidableEq ι] in
theorem alignment_active_indicator (S : Finset ι) (v : ι → Bool)
    [Decidable (restriction (S := S) (alignmentSpinPi.symm v) = alignmentZeroSpin S)] :
    (if restriction (S := S) (alignmentSpinPi.symm v) = alignmentZeroSpin S then (1:ℂ) else 0) =
      ∏ i ∈ S, if v i then (0:ℂ) else 1 := by
  by_cases h : restriction (S := S) (alignmentSpinPi.symm v) = alignmentZeroSpin S
  · rw [ite_eq_left h]
    symm
    apply Finset.prod_eq_one
    intro i hi
    have he := congrFun h (⟨i,hi⟩ : S)
    change v i = false at he
    simp [he]
  · rw [ite_eq_right h]
    symm
    obtain ⟨k,hk⟩ : ∃ k : S, v k.1 = true := by
      by_contra! he
      apply h
      funext i
      exact Bool.eq_false_of_not_eq_true (he i)
    exact Finset.prod_eq_zero k.2 (by simp [hk])

theorem alignment_weightedChosen_offdiag (p : ι → ℝ) (S : Finset ι)
    (e e' : Spin (Finset.univ : Finset ι)) (he : e ≠ e') :
    weightedLiftHet p (Finset.subset_univ S) (alignmentChosenProjector S) e e' = 0 := by
  rw [weightedLift_entryHet]
  split
  · rename_i hbare
    have hact : restriction (S := S) e ≠ restriction (S := S) e' := by
      intro h
      apply he
      funext i
      by_cases hi : i.1 ∈ S
      · exact congrFun h (⟨i.1,hi⟩ : S)
      · exact congrFun hbare (⟨i.1,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩ : ↑((Finset.univ : Finset ι) \ S))
    simp [alignmentChosenProjector,Matrix.diagonal_apply_ne _ hact]
  · rfl

theorem alignment_weightedChosen_diag (p m : ι → ℝ) (S : Finset ι) (v : ι → Bool) :
    (alignmentSectorMass m S : ℂ) *
      weightedLiftHet p (Finset.subset_univ S) (alignmentChosenProjector S)
        (alignmentSpinPi.symm v) (alignmentSpinPi.symm v) =
      ∏ i, if i ∈ S then (m i : ℂ)*(if v i then 0 else 1) else ((1-m i : ℝ):ℂ)*spinProb p i (v i) := by
  classical
  rw [weightedLift_entryHet, ite_eq_left rfl, alignmentChosenProjector, Matrix.diagonal_apply_eq]
  rw [alignment_active_indicator]
  have hs : spinMass p (restriction (S := Finset.univ \ S) (alignmentSpinPi.symm v)) =
      ∏ i ∈ Finset.univ \ S, spinProb p i (v i) := by
    unfold spinMass
    exact Finset.prod_coe_sort _ (fun i => spinProb p i (v i))
  rw [hs,alignmentSectorMass_product, Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_prod]
  let f (i : ι) : ℂ := if i ∈ S then (m i : ℂ)*(if v i then 0 else 1)
    else ((1-m i : ℝ):ℂ)*spinProb p i (v i)
  change _ = ∏ i, f i
  rw [← Finset.prod_sdiff (f := f) (Finset.subset_univ S)]
  have hleft : (∏ i ∈ Finset.univ \ S, f i) = (∏ i ∈ Finset.univ \ S, ((1-m i : ℝ):ℂ)) *
      ∏ i ∈ Finset.univ \ S, spinProb p i (v i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => by simp [f,(Finset.mem_sdiff.mp hi).2])
  have hright : (∏ i ∈ S, f i) = (∏ i ∈ S, (m i : ℂ)) * ∏ i ∈ S, if v i then (0:ℂ) else 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i hi => by simp [f,hi])
  rw [hleft,hright]
  ac_rfl

noncomputable def alignmentMixedBias (p m : ι → ℝ) (i : ι) : ℝ := p i+(1-p i)*m i

theorem alignedMixture_matrix (p m : ι → ℝ) :
    (alignmentMixture p m alignmentChosenProjector).submatrix alignmentSpinPi.symm alignmentSpinPi.symm =
      rd (heterogeneousMass (fun i => alignmentLocalMass (1-alignmentMixedBias p m i))) := by
  ext v w
  by_cases hv : v = w
  · subst w
    simp only [Matrix.submatrix_apply,alignmentMixture,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      alignment_weightedChosen_diag,rd,Matrix.diagonal_apply_eq,heterogeneousMass,Complex.ofReal_prod]
    let f (i : ι) (b : Bool) : ℂ :=
      if b then (m i : ℂ)*(if v i then 0 else 1) else ((1-m i : ℝ):ℂ)*spinProb p i (v i)
    have he := Fintype.sum_equiv alignmentSubsetEquiv (fun b => ∏ i, f i (b i))
      (fun S => ∏ i, f i (decide (i ∈ S)))
      (fun b => by change (∏ i, f i (b i)) = ∏ i, f i (alignmentSubsetEquiv.symm (alignmentSubsetEquiv b) i)
                   rw [Equiv.symm_apply_apply])
    rw [show (∑ S : Finset ι, ∏ i, if i ∈ S then (m i : ℂ)*(if v i then 0 else 1)
        else ((1-m i : ℝ):ℂ)*spinProb p i (v i)) = ∑ S : Finset ι, ∏ i, f i (decide (i ∈ S)) by
      apply Finset.sum_congr rfl
      intro S _
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [f,h]]
    rw [← he,← Fintype.prod_sum f]
    apply Finset.prod_congr rfl
    intro i _
    cases h : v i <;> simp [f,spinProb,alignmentLocalMass,alignmentMixedBias,h] <;> ring
  · have he : alignmentSpinPi.symm v ≠ alignmentSpinPi.symm w := fun h => hv (alignmentSpinPi.symm.injective h)
    simp only [rd,Matrix.diagonal_apply_ne _ hv,Matrix.submatrix_apply,alignmentMixture,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,alignment_weightedChosen_offdiag _ _ _ _ he,
      mul_zero,Finset.sum_const_zero]

theorem alignedMixture_entropy (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1)
    (hm : ∀ i, m i ∈ Icc (0:ℝ) 1) :
    matEntropy (alignmentMixture_psd p m (fun i => ⟨by linarith [(hp i).1],(hp i).2⟩)
      hm alignmentChosenProjector alignmentChosenProjector_psd).isHermitian =
        ∑ i, Real.binEntropy (p i+(1-p i)*m i) := by
  let q i := alignmentLocalMass (1-alignmentMixedBias p m i)
  have hPsd := alignmentMixture_psd p m (fun i => ⟨by linarith [(hp i).1],(hp i).2⟩)
    hm alignmentChosenProjector alignmentChosenProjector_psd
  have he := alignedMixture_matrix p m
  have hh : ((alignmentMixture p m alignmentChosenProjector).submatrix alignmentSpinPi.symm alignmentSpinPi.symm).IsHermitian :=
    he ▸ rd_herm (heterogeneousMass q)
  rw [← entropy_reindex hPsd.isHermitian alignmentSpinPi.symm hh]
  have hswap : matEntropy hh = matEntropy (rd_herm (heterogeneousMass q)) := by
    rw [matEntropy_eq_entropyCFC,matEntropy_eq_entropyCFC,he]
  rw [hswap,diagonal_entropy]
  change probabilityEntropy (heterogeneousMass q) = _
  rw [heterogeneousMass_entropy_nonnegative q]
  · simp_rw [q, alignmentLocalMass_entropy, Real.binEntropy_one_sub, alignmentMixedBias]
  · intro i b
    have h1 := mul_nonneg (sub_nonneg.mpr (hp i).2) (hm i).1
    have h2 := mul_nonneg (sub_nonneg.mpr (hp i).2) (sub_nonneg.mpr (hm i).2)
    cases b <;> simp [q,alignmentLocalMass,alignmentMixedBias] <;> linarith only [h1,h2,(hp i).1]
  · exact fun i => alignmentLocalMass_normalizes _

#print axioms alignedMixture_matrix
#print axioms alignedMixture_entropy
end HeterogeneousPlatypus

namespace HeterogeneousPlatypus
open Matrix Finset Set Filter PlatypusSectorAverage PlatypusTraceExpVariational
open PlatypusConcreteBudget PlatypusProductEntropy PlatypusDiagonalFunctional
open scoped ComplexOrder Topology Kronecker
set_option maxHeartbeats 450000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem alignmentMixture_continuous
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ) :
    Continuous (fun z : (ι → ℝ) × (ι → ℝ) => alignmentMixture z.1 z.2 ω) := by
  apply continuous_pi; intro e
  apply continuous_pi; intro e'
  simp only [alignmentMixture, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, weightedLift_entryHet]
  apply continuous_finsetSum
  intro S _
  apply Continuous.mul
  · apply Complex.continuous_ofReal.comp
    unfold alignmentSectorMass
    apply continuous_finsetProd
    intro i _
    by_cases hi : i ∈ S
    · exact (show Continuous (fun z : (ι → ℝ) × (ι → ℝ) => z.2 i) from
        (continuous_apply i).comp continuous_snd).congr (fun z => by simp [alignmentLocalMass,hi])
    · exact ((continuous_const (y := (1:ℝ))).sub ((continuous_apply i).comp continuous_snd)).congr
        (fun z => by simp [alignmentLocalMass,hi])
  · split
    · apply Continuous.mul _ continuous_const
      unfold spinMass
      apply continuous_finsetProd
      intro i _
      unfold spinProb
      cases restriction (S := Finset.univ \ S) e i <;> simp only [
        Bool.false_eq_true, ite_false, ite_true]
      · exact Complex.continuous_ofReal.comp ((continuous_apply i.1).comp continuous_fst)
      · exact Complex.continuous_ofReal.comp (continuous_const.sub ((continuous_apply i.1).comp continuous_fst))
    · exact continuous_const

omit [Fintype ι] [DecidableEq ι] in
noncomputable def alignmentPath (a : ι → ℝ) (t : ℝ) (i : ι) : ℝ := (1-t)/2+t*a i

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentPath_continuous (a : ι → ℝ) : Continuous (alignmentPath a) := by
  apply continuous_pi
  intro i
  unfold alignmentPath
  fun_prop

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentPath_one (a : ι → ℝ) : alignmentPath a 1 = a := by
  funext i
  simp [alignmentPath]

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentPath_Ioo {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc (0:ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : ι) : alignmentPath a t i ∈ Ioo (0:ℝ) 1 := by
  have h₁ := mul_nonneg ht.1.le (ha i).1
  have h₂ := mul_nonneg ht.1.le (sub_nonneg.mpr (ha i).2)
  have h₃ := ht.2
  unfold alignmentPath
  exact ⟨by linarith only [h₁,h₃], by nlinarith only [h₂,h₃]⟩

omit [Fintype ι] [DecidableEq ι] in
theorem alignmentPath_Ico {a : ι → ℝ} (ha : ∀ i, a i ∈ Icc (1/2:ℝ) 1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (i : ι) : alignmentPath a t i ∈ Ico (1/2:ℝ) 1 := by
  have h₁ := mul_nonneg ht.1.le (sub_nonneg.mpr (ha i).1)
  have h₂ := alignmentPath_Ioo (fun i => ⟨by linarith [(ha i).1],(ha i).2⟩) ht i
  exact ⟨by unfold alignmentPath; nlinarith only [h₁], h₂.2⟩


theorem alignmentEntropy_continuousOn_density
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1) :
    ContinuousOn (fun z : (ι → ℝ) × (ι → ℝ) => entropyCFC (alignmentMixture z.1 z.2 ω))
      {z | (∀ i, z.1 i ∈ Icc (0:ℝ) 1) ∧ (∀ i, z.2 i ∈ Icc (0:ℝ) 1)} := by
  apply entropyCFC_cont_densityHet.comp (alignmentMixture_continuous ω).continuousOn
  intro z hz
  exact ⟨alignmentMixture_psd _ _ hz.1 hz.2 ω hω, alignmentMixture_trace _ _ ω hω1⟩

theorem independent_product_entropy_alignment_closed_cfc
    (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1) :
    (∑ i, Real.binEntropy (p i+(1-p i)*m i)) ≤ entropyCFC (alignmentMixture p m ω) := by
  let D : Set ((ι → ℝ) × (ι → ℝ)) :=
    {z | (∀ i, z.1 i ∈ Icc (0:ℝ) 1) ∧ (∀ i, z.2 i ∈ Icc (0:ℝ) 1)}
  let B (t : ℝ) := (alignmentPath p t, alignmentPath m t)
  have hB : Continuous B := (alignmentPath_continuous p).prodMk (alignmentPath_continuous m)
  have hB1 : B 1 = (p,m) := by simp only [B,alignmentPath_one]
  have hD : (p,m) ∈ D := ⟨fun i => ⟨by linarith [(hp i).1],(hp i).2⟩,hm⟩
  have hevent : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono
      (show 𝓝[<] (1:ℝ) ≤ 𝓝 (1:ℝ) from nhdsWithin_le_nhds)] with t ht hₜ
    exact ⟨hₜ,ht⟩
  have hBt : Tendsto B (𝓝[<] (1:ℝ)) (𝓝[D] (p,m)) := by
    rw [tendsto_nhdsWithin_iff]
    have ht : Tendsto B (𝓝 (1:ℝ)) (𝓝 (B 1)) := hB.continuousAt.tendsto
    rw [hB1] at ht
    refine ⟨ht.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hevent] with t ht
    have htp := alignmentPath_Ico hp ht
    have htm := alignmentPath_Ioo hm ht
    exact ⟨fun i => ⟨by linarith [(htp i).1],(htp i).2.le⟩, fun i => ⟨(htm i).1.le,(htm i).2.le⟩⟩
  let E (z : (ι → ℝ) × (ι → ℝ)) := entropyCFC (alignmentMixture z.1 z.2 ω)
  have hE : ContinuousOn E D := alignmentEntropy_continuousOn_density ω hω hω1
  have hEt : Tendsto E (𝓝[D] (p,m)) (𝓝 (E (p,m))) := (hE (p,m) hD).tendsto
  let R : ℝ → ℝ := E ∘ B
  have hR : Tendsto R (𝓝[<] (1:ℝ)) (𝓝 (E (p,m))) := Tendsto.comp hEt hBt
  let L (t : ℝ) := ∑ i, Real.binEntropy
    (alignmentPath p t i + (1-alignmentPath p t i) * alignmentPath m t i)
  have hL : Continuous L := by
    unfold L
    apply continuous_finsetSum
    intro i _
    have hpi : Continuous (fun t => alignmentPath p t i) := (continuous_apply i).comp (alignmentPath_continuous p)
    have hmi : Continuous (fun t => alignmentPath m t i) := (continuous_apply i).comp (alignmentPath_continuous m)
    exact Real.binEntropy_continuous.comp (hpi.add ((continuous_const.sub hpi).mul hmi))
  have hL1 : L 1 = ∑ i, Real.binEntropy (p i+(1-p i)*m i) := by simp only [L,alignmentPath_one]
  have hLt : Tendsto L (𝓝[<] (1:ℝ)) (𝓝 (L 1)) :=
    hL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [hL1] at hLt
  have hle : ∀ᶠ t in 𝓝[<] (1:ℝ), L t ≤ R t := by
    filter_upwards [hevent] with t ht
    have htp := alignmentPath_Ico hp ht
    have htm := alignmentPath_Ioo hm ht
    have hi := independent_product_entropy_alignment_interior (alignmentPath p t) (alignmentPath m t) htp htm ω hω hω1
    rw [matEntropy_eq_entropyCFC] at hi
    change (∑ i, Real.binEntropy
      (alignmentPath p t i + (1-alignmentPath p t i) * alignmentPath m t i)) ≤
        entropyCFC (alignmentMixture (alignmentPath p t) (alignmentPath m t) ω)
    exact hi
  exact le_of_tendsto_of_tendsto hLt hR hle

theorem independent_product_entropy_alignment_closed
    (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1) :
    (∑ i, Real.binEntropy (p i+(1-p i)*m i)) ≤
      matEntropy (alignmentMixture_psd p m (fun i => ⟨by linarith [(hp i).1], (hp i).2⟩) hm ω hω).isHermitian := by
  rw [matEntropy_eq_entropyCFC]
  exact independent_product_entropy_alignment_closed_cfc p m hp hm ω hω hω1

#print axioms alignmentEntropy_continuousOn_density
#print axioms independent_product_entropy_alignment_closed
end HeterogeneousPlatypus

namespace HeterogeneousPlatypus
open Matrix Finset Set PlatypusSectorAverage PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact minimum for independent sector choices, over all (possibly entangled)
PSD trace-one sector states. Inputs use the ordered local eigenbases of the
erased qubits; they are not required to have any shared tensor structure. -/
theorem independent_product_entropy_alignment_minimum
    (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1) :
    IsLeast {s : ℝ | ∃ ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ,
      (∀ S, (ω S).PosSemidef) ∧ (∀ S, (ω S).trace = 1) ∧
        entropyCFC (alignmentMixture p m ω) = s}
      (∑ i, Real.binEntropy (p i+(1-p i)*m i)) := by
  refine ⟨⟨alignmentChosenProjector,alignmentChosenProjector_psd,alignmentChosenProjector_trace,?_⟩,?_⟩
  · have h := alignedMixture_entropy p m hp hm
    rw [matEntropy_eq_entropyCFC] at h
    exact h
  · rintro s ⟨ω,hω,hω1,rfl⟩
    exact independent_product_entropy_alignment_closed_cfc p m hp hm ω hω hω1

theorem independent_product_entropy_alignment_unitary
    (p m : ι → ℝ) (hp : ∀ i, p i ∈ Icc (1/2:ℝ) 1) (hm : ∀ i, m i ∈ Icc (0:ℝ) 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace = 1)
    (U : Matrix (Spin (Finset.univ : Finset ι)) (Spin (Finset.univ : Finset ι)) ℂ)
    (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) :
    (∑ i, Real.binEntropy (p i+(1-p i)*m i)) ≤ entropyCFC (U * alignmentMixture p m ω * Uᴴ) := by
  have hP := alignmentMixture_psd p m (fun i => ⟨by linarith [(hp i).1],(hp i).2⟩) hm ω hω
  have hE := PlatypusUnitaryEntropy.entropy_unitary hP.isHermitian
    (hP.mul_mul_conjTranspose_same U).isHermitian hU hU'
  simp only [matEntropy_eq_entropyCFC] at hE
  rw [hE]
  exact independent_product_entropy_alignment_closed_cfc p m hp hm ω hω hω1

#print axioms independent_product_entropy_alignment_minimum
#print axioms independent_product_entropy_alignment_unitary
end HeterogeneousPlatypus
