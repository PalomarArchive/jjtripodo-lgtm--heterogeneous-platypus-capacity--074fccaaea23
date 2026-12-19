module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy


public import BiasedPhysicalGibbs
public import PlatypusSurvivingPinch
public import PlatypusSurvivingBlocks
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix PlatypusGibbsDensity PlatypusOneSiteBudget PlatypusInertiaResolvent
open PlatypusPauliBlocks PlatypusBlockEntropy PlatypusFrenkelMidpoint PlatypusSurvivingPinch
open PlatypusTraceExpVariational PlatypusFrenkelEntropy PlatypusMatrixLogWeights
open PlatypusFixedPinchDPI PlatypusUnitaryPinchDPI
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weightedLift (p : ℝ) (W : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  blockDiagonal (fun b : Bool => ((if b then 1-p else p : ℝ) : ℂ) • W)

theorem weightedLift_pd (p : ℝ) (hp : 0 < p) (hp1 : p < 1)
    {W : Matrix ι ι ℂ} (hW : W.PosDef) : (weightedLift p W).PosDef := by
  apply block_posDef
  intro b
  apply hW.smul
  apply Complex.zero_lt_real.mpr
  cases b
  · simpa using hp
  · simpa using sub_pos.mpr hp1

omit [DecidableEq ι] in
theorem weightedLift_pair (p : ℝ) (W : Matrix ι ι ℂ)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    (weightedLift p W * M).trace =
      (W * ((p : ℂ) • siteBlocks M false + ((1-p : ℝ) : ℂ) • siteBlocks M true)).trace := by
  have hb (i : ι) (b : Bool) : (weightedLift p W * M : Matrix (ι × Bool) (ι × Bool) ℂ) (i,b) (i,b) =
      ((if b then 1-p else p : ℝ) : ℂ) * (W * siteBlocks M b : Matrix ι ι ℂ) i i := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, weightedLift, Matrix.blockDiagonal_apply,
      Matrix.smul_apply, smul_eq_mul, siteBlocks, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    cases b <;> simp [mul_assoc]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hb, Fintype.sum_bool,
    Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  simp

theorem weightedLift_entropy {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {W : Matrix ι ι ℂ} (hW : W.PosDef) (ht : W.trace = 1) :
    matEntropy (weightedLift_pd p hp hp1 hW).isHermitian =
      matEntropy hW.isHermitian + Real.binEntropy p := by
  let hR (b : Bool) := smul_hermitian hW.isHermitian (if b then 1-p else p)
  change matEntropy (block_hermitian _ hR) = _
  rw [block_entropy _ hR, Fintype.sum_bool]
  have hf := entropy_scale hW.isHermitian hp
  have hg := entropy_scale hW.isHermitian (sub_pos.mpr hp1)
  change matEntropy (hR false) = _ at hf
  change matEntropy (hR true) = _ at hg
  rw [ht, Complex.one_re] at hf hg
  rw [hf, hg, Real.binEntropy]
  simp only [Real.log_inv]
  ring

theorem weightedLift_relativeEntropy {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {W : Matrix ι ι ℂ} (hW : W.PosDef) (ht : W.trace = 1)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef) :
    entropyDifference (weightedLift p W) A (weightedLift_pd p hp hp1 hW).isHermitian hA.isHermitian =
      -(matEntropy hW.isHermitian + (W * biasedLog p A hA).trace.re) - Real.binEntropy p := by
  have hp' := congrArg Complex.re (weightedLift_pair p W (spectralMatrix hA.isHermitian Real.log))
  change _ = (W * ((p : ℂ) • siteBlock (spectralMatrix hA.isHermitian Real.log) false +
    ((1-p : ℝ) : ℂ) • siteBlock (spectralMatrix hA.isHermitian Real.log) true)).trace.re at hp'
  rw [← biasedLog_eq p A hA] at hp'
  have he := weightedLift_entropy hp hp1 hW ht
  unfold entropyDifference matEntropy at *
  rw [hp']
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem weightedLift_pinch (p : ℝ) [Fintype ι] (U W : Matrix ι ι ℂ) :
    midpoint (weightedLift p W)
      (blockDiagonal (fun _ : Bool => U) * weightedLift p W *
      (blockDiagonal (fun _ : Bool => U))ᴴ) =
    weightedLift p (midpoint W (U * W * Uᴴ)) := by
  unfold weightedLift
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul, block_midpoint]
  apply congrArg blockDiagonal
  funext b
  simp only [Matrix.mul_smul, Matrix.smul_mul, PlatypusFrenkelMidpoint.midpoint, ← smul_add, smul_smul, mul_comm]


noncomputable def biasedGeom (p : ℝ)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef) : ℝ :=
  (matExp (biasedLog_hermitian p A hA)).trace.re

theorem biasedGeom_rest_pinch [Nonempty ι] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef) :
    let V := blockDiagonal (fun _ : Bool => U)
    let hV : Vᴴ * V = 1 := by
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      simp only [hu]
      exact blockDiagonal_one
    biasedGeom p hA ≤ biasedGeom p (positive_pinch hA hV) := by
  dsimp only
  let V := blockDiagonal (fun _ : Bool => U)
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  let W := gibbs (biasedLog_hermitian p A hA)
  have hw : W.PosDef := gibbs_pd _
  have ht : W.trace = 1 := gibbs_trace _
  let W' := PlatypusFrenkelMidpoint.midpoint W (U * W * Uᴴ)
  have hw' : W'.PosDef := positive_pinch hw hu
  have ht' : W'.trace = 1 := (pinch_trace U W hu).trans ht
  have hl := weightedLift_pd p hp hp1 hw
  have hl' := positive_pinch hl hv
  have hA' := positive_pinch hA hv
  have hd := relativeEntropy_unitary_pinch hv hl.posSemidef hA.posSemidef
    hl'.posSemidef hA'.posSemidef
    (fun i hi => False.elim ((hA.eigenvalues_pos i).ne' hi))
    (fun i hi => False.elim ((hA'.eigenvalues_pos i).ne' hi))
  let P := PlatypusFrenkelMidpoint.midpoint A (V * A * Vᴴ)
  have he : PlatypusFrenkelMidpoint.midpoint (weightedLift p W) (V * weightedLift p W * Vᴴ)
      = weightedLift p W' := weightedLift_pinch p U W
  have hdc {X Y Z : Matrix (ι × Bool) (ι × Bool) ℂ} (hX : X.IsHermitian)
      (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (h : X = Y) :
      entropyDifference X Z hX hZ = entropyDifference Y Z hY hZ := by subst Y; rfl
  change entropyDifference (PlatypusFrenkelMidpoint.midpoint (weightedLift p W)
      (V * weightedLift p W * Vᴴ)) P hl'.isHermitian hA'.isHermitian ≤
      entropyDifference (weightedLift p W) A hl.isHermitian hA.isHermitian at hd
  rw [hdc _ (weightedLift_pd p hp hp1 hw').isHermitian _ he,
    weightedLift_relativeEntropy hp hp1 hw' ht' hA',
    weightedLift_relativeEntropy hp hp1 hw ht hA] at hd
  have h1 := gibbs_inequality (biasedLog_hermitian p P hA') hw'.posSemidef ht'
  have h0 := gibbs_attain (biasedLog_hermitian p A hA)
  change (W * biasedLog p A hA).trace.re + matEntropy hw.isHermitian = _ at h0
  have hlog : Real.log (biasedGeom p hA) ≤ Real.log (biasedGeom p hA') := by
    change Real.log (matExp (biasedLog_hermitian p A hA)).trace.re ≤
      Real.log (matExp (biasedLog_hermitian p P hA')).trace.re
    linarith
  exact (Real.log_le_log_iff (z_positive _) (z_positive _)).mp hlog


open PlatypusSurvivingBlocks PlatypusBlockLogShift

theorem biasedGeom_balanced_blocks (p : ℝ)
    (B : Bool → Matrix (ι × Bool) (ι × Bool) ℂ)
    (hB : ∀ c, (B c).PosDef)
    (hC : ((blockDiagonal (fun c => ((1/2 : ℝ) : ℂ) • B c)).submatrix
      swapSites swapSites).PosDef) :
    biasedGeom p hC = (biasedGeom p (hB false) + biasedGeom p (hB true))/2 := by
  let H := fun c => biasedLog_hermitian p (B c) (hB c)
  let K := fun c => biasedLog p (B c) (hB c) - (Real.log 2 : ℂ) • (1 : Matrix ι ι ℂ)
  have hK (c : Bool) : (K c).IsHermitian :=
    (H c).sub (smul_hermitian Matrix.isHermitian_one (Real.log 2))
  have hLog : biasedLog p _ hC = blockDiagonal K := by
    rw [biasedLog_eq, spectral_reindex
      (block_hermitian _ (fun c => smul_hermitian (hB c).isHermitian (1/2))) _ hC.isHermitian,
      log_balanced_blocks B hB]
    change (p : ℂ) • siteBlocks _ false + ((1-p : ℝ) : ℂ) • siteBlocks _ true = _
    rw [blocks_swapped, blocks_swapped, ← blockDiagonal_smul, ← blockDiagonal_smul, ← blockDiagonal_add]
    apply congrArg blockDiagonal
    funext c
    simp only [Pi.add_apply, Pi.smul_apply]
    unfold K
    rw [biasedLog_eq]
    have hb (b : Bool) :
        siteBlocks (spectralMatrix (hB c).isHermitian Real.log - (Real.log 2 : ℂ) • 1) b =
          siteBlocks (spectralMatrix (hB c).isHermitian Real.log) b - (Real.log 2 : ℂ) • 1 := by
      ext i j
      simp [siteBlocks, Matrix.one_apply, Prod.ext_iff]
    rw [hb, hb]
    ext i j
    simp only [siteBlocks, siteBlock, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have he := traceExp_congr (biasedLog_hermitian p _ hC) (block_hermitian K hK) hLog
  unfold biasedGeom
  rw [he, block_trace_exp K hK, Fintype.sum_bool]
  simp only [expShift_balanced (H _) (hK _), Matrix.trace_smul, smul_eq_mul, Complex.add_re]
  have hs (x : ℂ) : ((1/2 : ℂ) * x).re = x.re/2 := by
    have he : (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.re_ofReal_mul]
    ring
  rw [hs, hs]
  unfold H
  ring

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.weightedLift_relativeEntropy
#print axioms HeterogeneousPlatypus.weightedLift_pinch

#print axioms HeterogeneousPlatypus.biasedGeom_rest_pinch

#print axioms HeterogeneousPlatypus.biasedGeom_balanced_blocks
