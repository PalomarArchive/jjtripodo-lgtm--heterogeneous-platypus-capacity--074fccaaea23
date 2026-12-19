module
public import PlatypusGibbsMarginal

@[expose] public section
namespace PlatypusSurvivingPinch
open Matrix PlatypusBlockEntropy PlatypusInertiaResolvent PlatypusMatrixLogWeights
open PlatypusOneSiteBudget PlatypusFrenkelMidpoint PlatypusGibbsMarginal
open PlatypusTraceExpVariational PlatypusFrenkelEntropy PlatypusGibbsDensity
open PlatypusFixedPinchDPI PlatypusSpectralComposition
set_option maxHeartbeats 1500000
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem block_posDef (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    (blockDiagonal A).PosDef := by
  let L := fun k => spectralMatrix (hA k).isHermitian Real.log
  let hL := fun k => form_hermitian (hA k).isHermitian Real.log
  have h := matExp_pd (block_hermitian L hL)
  unfold matExp at h
  rw [spectral_block L hL] at h
  have he (k : κ) : spectralMatrix (hL k) Real.exp = A k := exp_log_pd (hA k)
  simpa only [he] using h

omit [Fintype κ] [DecidableEq κ] in
theorem uniformLift_pd {W : Matrix ι ι ℂ} (hW : W.PosDef) : (uniformLift W).PosDef :=
  block_posDef _ (fun _ => hW.smul (show (0:ℂ) < ((1/2 : ℝ) : ℂ) from (by norm_num)))

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
theorem lift_pinch (U W : Matrix ι ι ℂ) :
    PlatypusFrenkelMidpoint.midpoint (uniformLift W)
      (blockDiagonal (fun _ : Bool => U) * uniformLift W *
      (blockDiagonal (fun _ : Bool => U))ᴴ) =
    uniformLift (PlatypusFrenkelMidpoint.midpoint W (U * W * Uᴴ)) := by
  unfold uniformLift
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_mul,
    PlatypusPauliBlocks.block_midpoint]
  apply congrArg blockDiagonal
  funext b
  simp only [Matrix.mul_smul, Matrix.smul_mul, PlatypusFrenkelMidpoint.midpoint,
    ← smul_add, smul_smul]

omit [Fintype κ] [DecidableEq κ] in
theorem siteGeom_pinch_rest [Nonempty ι] (U : Matrix ι ι ℂ) (hu : Uᴴ * U = 1)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef) :
    let V := blockDiagonal (fun _ : Bool => U)
    let hV : Vᴴ * V = 1 := by
      rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
      simp only [hu]
      exact blockDiagonal_one
    siteGeom hA.isHermitian ≤ siteGeom (positive_pinch hA hV).isHermitian := by
  dsimp only
  let V := blockDiagonal (fun _ : Bool => U)
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  let W := gibbs (siteLogAvg_herm hA.isHermitian)
  have hw : W.PosDef := gibbs_pd _
  have ht : W.trace = 1 := gibbs_trace _
  let W' := PlatypusFrenkelMidpoint.midpoint W (U * W * Uᴴ)
  have hw' : W'.PosDef := positive_pinch hw hu
  have ht' : W'.trace = 1 := (PlatypusUnitaryPinchDPI.pinch_trace U W hu).trans ht
  have hl := uniformLift_pd hw
  have hl' := positive_pinch hl hv
  have hp := positive_pinch hA hv
  have hd := PlatypusUnitaryPinchDPI.relativeEntropy_unitary_pinch hv hl.posSemidef hA.posSemidef
    hl'.posSemidef hp.posSemidef
    (fun i hi => False.elim ((hA.eigenvalues_pos i).ne' hi))
    (fun i hi => False.elim ((hp.eigenvalues_pos i).ne' hi))
  let P := PlatypusFrenkelMidpoint.midpoint A (V * A * Vᴴ)
  have he : PlatypusFrenkelMidpoint.midpoint (uniformLift W) (V * uniformLift W * Vᴴ)
      = uniformLift W' := lift_pinch U W
  have hdc {X Y Z : Matrix (ι × Bool) (ι × Bool) ℂ} (hX : X.IsHermitian)
      (hY : Y.IsHermitian) (hZ : Z.IsHermitian) (h : X = Y) :
      entropyDifference X Z hX hZ = entropyDifference Y Z hY hZ := by subst Y; rfl
  have hlw := gibbs_uniformLift_bound hw'.posSemidef ht' hp.isHermitian
  have hla := gibbs_uniformLift_attain hA.isHermitian
  change entropyDifference (PlatypusFrenkelMidpoint.midpoint (uniformLift W)
      (V * uniformLift W * Vᴴ)) P hl'.isHermitian hp.isHermitian ≤
      entropyDifference (uniformLift W) A hl.isHermitian hA.isHermitian at hd
  rw [hdc _ (uniformLift_herm hw'.isHermitian) _ he] at hd
  change entropyDifference (uniformLift W) A hl.isHermitian hA.isHermitian = _ at hla
  have hlog : Real.log (siteGeom hA.isHermitian) ≤ Real.log (siteGeom hp.isHermitian) := by
    linarith
  exact (Real.log_le_log_iff (z_positive _) (z_positive _)).mp hlog

#print axioms siteGeom_pinch_rest
end PlatypusSurvivingPinch
