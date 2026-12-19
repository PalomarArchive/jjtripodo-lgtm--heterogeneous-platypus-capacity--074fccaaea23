module

public import PlatypusGibbsDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PhysicalGibbsCompression
public import GibbsInterfaces
public import PlatypusOneSiteBudget

@[expose] public section






namespace HeterogeneousPlatypus
open PlatypusGibbsDensity PlatypusTraceExpVariational PlatypusInertiaResolvent
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem weighted_log_trace_exp
    {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let hL := (smul_hermitian hH a).add (smul_hermitian hK (1-a))
    Real.log (matExp hL).trace.re ≤
      a * Real.log (matExp hH).trace.re + (1-a) * Real.log (matExp hK).trace.re := by
  let hL := (smul_hermitian hH a).add (smul_hermitian hK (1-a))
  let T := gibbs hL
  have hT := (gibbs_pd hL).posSemidef
  have ht := gibbs_trace hL
  have h0 := gibbs_attain hL
  have h1 := mul_le_mul_of_nonneg_left (gibbs_inequality hH hT ht) ha
  have h2 := mul_le_mul_of_nonneg_left (gibbs_inequality hK hT ht) (sub_nonneg.mpr ha')
  change (T * ((a : ℂ) • H + ((1-a : ℝ) : ℂ) • K)).trace.re + _ = _ at h0
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul] at h0
  linarith

theorem weighted_trace_exp
    {H K : Matrix ι ι ℂ} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let hL := (smul_hermitian hH a).add (smul_hermitian hK (1-a))
    (matExp hL).trace.re ≤
      (matExp hH).trace.re ^ a * (matExp hK).trace.re ^ (1-a) := by
  let hL := (smul_hermitian hH a).add (smul_hermitian hK (1-a))
  have hh := Real.exp_le_exp.mpr (weighted_log_trace_exp hH hK ha ha')
  rw [Real.exp_log (z_positive hL), Real.exp_add, mul_comm a, mul_comm (1-a),
    ← Real.rpow_def_of_pos (z_positive hH), ← Real.rpow_def_of_pos (z_positive hK)] at hh
  exact hh

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.weighted_log_trace_exp
#print axioms HeterogeneousPlatypus.weighted_trace_exp






namespace HeterogeneousPlatypus
open PlatypusOneSiteBudget PlatypusInertiaResolvent PlatypusTraceExpVariational PlatypusGibbsDensity
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def biasedLog (p : ℝ)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) : Matrix ι ι ℂ :=
  ((2*(1-p) : ℝ) : ℂ) • siteLogAvg hM.isHermitian +
    ((1-2*(1-p) : ℝ) : ℂ) • compressedLog M hM

omit [Nonempty ι] in
theorem biasedLog_hermitian (p : ℝ)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) : (biasedLog p M hM).IsHermitian :=
  (smul_hermitian (siteLogAvg_herm hM.isHermitian) _).add
    (smul_hermitian (compressedLog_hermitian M hM) _)

omit [Nonempty ι] in
theorem biasedLog_eq (p : ℝ)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    biasedLog p M hM =
      (p : ℂ) • siteBlock (PlatypusMatrixLogWeights.spectralMatrix hM.isHermitian Real.log) false +
      ((1-p : ℝ) : ℂ) • siteBlock (PlatypusMatrixLogWeights.spectralMatrix hM.isHermitian Real.log) true := by
  ext i j
  simp only [biasedLog, siteLogAvg, compressedLog, PlatypusFrenkelMidpoint.midpoint,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat, PlatypusPauliBlocks.siteBlocks, siteBlock]
  norm_num
  ring

theorem physical_biased_gibbs_bound {p x : ℝ} (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 < x) (hx1 : x < 1)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef)
    (h0 : siteGeom hM.isHermitian ≤ (x * (1-x)) ^ (1/2 : ℝ))
    (hv : (opTrace (siteBlock M false)).re ≤ x) :
    (matExp (biasedLog_hermitian p M hM)).trace.re ≤ x ^ p * (1-x) ^ (1-p) := by
  let hH := siteLogAvg_herm hM.isHermitian
  let hK := compressedLog_hermitian M hM
  have h := weighted_trace_exp hH hK (a := 2*(1-p)) (by linarith) (by linarith)
  change (matExp (biasedLog_hermitian p M hM)).trace.re ≤
    siteGeom hM.isHermitian ^ (2*(1-p)) * (matExp hK).trace.re ^ (1-2*(1-p)) at h
  rw [show 1-2*(1-p) = 2*p-1 by ring] at h
  exact biased_likelihood_bound hp hp1 hx hx1 (z_positive hH).le (z_positive hK).le h0
    ((gibbs_compressed_trace_le_born M hM).trans hv) h

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.biasedLog_eq
#print axioms HeterogeneousPlatypus.physical_biased_gibbs_bound
