module
public import PlatypusThermalDerivative

@[expose] public section
namespace PlatypusThermalSite
open Matrix
open PlatypusGibbsDensity PlatypusMatrixLogWeights PlatypusOneSiteBudget
open PlatypusFrenkelMidpoint PlatypusPauliBlocks PlatypusInertiaResolvent
open PlatypusThermalDerivative PlatypusBlockEntropy PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def siteAverage (A : Matrix (ι × Bool) (ι × Bool) ℂ) : Matrix ι ι ℂ :=
  PlatypusFrenkelMidpoint.midpoint (siteBlocks A false) (siteBlocks A true)

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem siteAverage_herm {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.IsHermitian) : (siteAverage A).IsHermitian :=
  smul_hermitian ((siteBlocks_hermitian hA false).add (siteBlocks_hermitian hA true)) (1/2)

omit [Fintype ι] [Nonempty ι] in
theorem siteAverage_shift (A : Matrix (ι × Bool) (ι × Bool) ℂ) (c d : ℝ) :
    siteAverage ((c : ℂ) • A + (d : ℂ) • (1 : Matrix (ι × Bool) (ι × Bool) ℂ)) =
      (c : ℂ) • siteAverage A + (d : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  simp [siteAverage, siteBlocks, PlatypusFrenkelMidpoint.midpoint,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.ext_iff]
  ring

omit [Nonempty ι] in
theorem real_traceExp_shift {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (d : ℝ)
    (hB : (A + (d : ℂ) • 1).IsHermitian) :
    (matExp hB).trace.re = Real.exp d * (matExp hA).trace.re := by
  rw [exp_shift hA d,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem gibbs_geom_ratio {H : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    let B := smul_hermitian hH (1/r)
    let A := smul_hermitian (siteAverage_herm hH) (1/r)
    siteGeom (gibbs_pd B).isHermitian = (matExp A).trace.re / (matExp B).trace.re := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  let A := smul_hermitian (siteAverage_herm hH) (1/r)
  let σ := gibbs B
  have hσ := gibbs_pd B
  let d := -Real.log (matExp B).trace.re
  have hD : (((1/r : ℝ) : ℂ) • siteAverage H + (d : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    A.add (smul_hermitian Matrix.isHermitian_one d)
  have hEq : siteLogAvg hσ.isHermitian =
      ((1/r : ℝ) : ℂ) • siteAverage H + (d : ℂ) • (1 : Matrix ι ι ℂ) := by
    change siteAverage (spectralMatrix hσ.isHermitian Real.log) = _
    rw [gibbs_log]
    change siteAverage (((1/r : ℝ) : ℂ) • H - (Real.log (matExp B).trace.re : ℂ) • 1) = _
    rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    exact siteAverage_shift _ _ _
  change (matExp (siteLogAvg_herm hσ.isHermitian)).trace.re = _
  rw [traceExp_congr (siteLogAvg_herm hσ.isHermitian) hD hEq, real_traceExp_shift A d hD]
  unfold d
  rw [Real.exp_neg, Real.exp_log (z_positive B)]
  change (matExp B).trace.re⁻¹ * (matExp A).trace.re = (matExp A).trace.re / (matExp B).trace.re
  exact mul_comm _ _

theorem gibbs_softTop_site {H : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    let B := smul_hermitian hH (1/r)
    let A := smul_hermitian (siteAverage_herm hH) (1/r)
    ((matExp B).trace.re)^r * (siteGeom (gibbs_pd B).isHermitian)^r = ((matExp A).trace.re)^r := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  let A := smul_hermitian (siteAverage_herm hH) (1/r)
  change ((matExp B).trace.re)^r * (siteGeom (gibbs_pd B).isHermitian)^r = _
  rw [gibbs_geom_ratio hH r, ← Real.mul_rpow (z_positive B).le
    (div_nonneg (z_positive A).le (z_positive B).le)]
  congr 1
  field_simp [(z_positive B).ne']

#print axioms gibbs_softTop_site
end PlatypusThermalSite
