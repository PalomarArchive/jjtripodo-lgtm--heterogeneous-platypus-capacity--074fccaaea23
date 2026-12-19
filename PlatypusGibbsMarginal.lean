module
public import PlatypusFixedPinchDPI

@[expose] public section
namespace PlatypusGibbsMarginal
open Matrix Finset
open PlatypusBlockEntropy PlatypusInertiaResolvent PlatypusMatrixLogWeights
open PlatypusOneSiteBudget PlatypusPauliBlocks PlatypusFrenkelMidpoint
open PlatypusTraceExpVariational PlatypusFrenkelEntropy PlatypusGibbsDensity
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def uniformLift (W : Matrix ι ι ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  blockDiagonal (fun _ : Bool => ((1/2 : ℝ) : ℂ) • W)

omit [Fintype ι] [DecidableEq ι] in
theorem uniformLift_herm {W : Matrix ι ι ℂ} (hW : W.IsHermitian) :
    (uniformLift W).IsHermitian :=
  block_hermitian _ (fun _ => smul_hermitian hW (1/2))

omit [DecidableEq ι] in
theorem trace_pair (W : Matrix ι ι ℂ) (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    (uniformLift W * M).trace = (W * PlatypusFrenkelMidpoint.midpoint (siteBlocks M false) (siteBlocks M true)).trace := by
  have hb (b : Bool) : siteBlocks (uniformLift W * M) b =
      ((1/2 : ℝ) : ℂ) • (W * siteBlocks M b) := by
    ext i j
    have hb' : siteBlocks (uniformLift W * M) b i j =
        ∑ k : ι, (((1/2 : ℝ) : ℂ) * W i k) * M (k,b) (j,b) := by
      simp only [siteBlocks, Matrix.mul_apply, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      cases b <;>
        simp [uniformLift, blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hb']
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_assoc]
    rfl
  have ht (X : Matrix (ι × Bool) (ι × Bool) ℂ) :
      X.trace = (siteBlocks X false).trace + (siteBlocks X true).trace := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_bool,
      siteBlocks, Finset.sum_add_distrib]
    exact add_comm _ _
  rw [ht, hb false, hb true]
  simp only [PlatypusFrenkelMidpoint.midpoint, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_smul, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem entropy_uniformLift {W : Matrix ι ι ℂ} (hW : W.IsHermitian)
    (htr : W.trace = 1) :
    matEntropy (uniformLift_herm hW) = matEntropy hW + Real.log 2 := by
  change matEntropy (block_hermitian _ (fun _ : Bool => smul_hermitian hW (1/2))) = _
  rw [block_entropy (fun _ : Bool => ((1/2 : ℝ) : ℂ) • W) (fun _ => smul_hermitian hW (1/2)), Fintype.sum_bool]
  simp only [entropy_scale hW (by norm_num : (0:ℝ)<1/2), htr, Complex.one_re]
  rw [one_div, Real.log_inv]
  ring

theorem relEntropy_uniformLift {W : Matrix ι ι ℂ} (hW : W.IsHermitian)
    (htr : W.trace = 1) {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :
    entropyDifference (uniformLift W) A (uniformLift_herm hW) hA =
      -(matEntropy hW + (W * siteLogAvg hA).trace.re) - Real.log 2 := by
  have hp := congrArg Complex.re (trace_pair W (spectralMatrix hA Real.log))
  change _ = (W * siteLogAvg hA).trace.re at hp
  unfold entropyDifference
  rw [hp]
  have he := entropy_uniformLift hW htr
  unfold matEntropy at he ⊢
  linarith

theorem gibbs_uniformLift_bound [Nonempty ι] {W : Matrix ι ι ℂ}
    (hW : W.PosSemidef) (htr : W.trace = 1)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :
    -Real.log (siteGeom hA) - Real.log 2 ≤
      entropyDifference (uniformLift W) A (uniformLift_herm hW.isHermitian) hA := by
  rw [relEntropy_uniformLift hW.isHermitian htr hA]
  have hg := gibbs_inequality (siteLogAvg_herm hA) hW htr
  change _ ≤ Real.log (siteGeom hA) at hg
  linarith

theorem gibbs_uniformLift_attain [Nonempty ι]
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :
    let H := siteLogAvg_herm hA
    entropyDifference (uniformLift (gibbs H)) A (uniformLift_herm (gibbs_pd H).isHermitian) hA =
      -Real.log (siteGeom hA) - Real.log 2 := by
  dsimp only
  rw [relEntropy_uniformLift (gibbs_pd (siteLogAvg_herm hA)).isHermitian (gibbs_trace _) hA]
  have hg := gibbs_attain (siteLogAvg_herm hA)
  change _ = Real.log (siteGeom hA) at hg
  linarith

#print axioms gibbs_uniformLift_bound
#print axioms gibbs_uniformLift_attain
end PlatypusGibbsMarginal
