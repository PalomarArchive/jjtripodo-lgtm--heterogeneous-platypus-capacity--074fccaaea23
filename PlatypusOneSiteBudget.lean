module
public import PlatypusPauliBlocks

@[expose] public section
namespace PlatypusOneSiteBudget
open Matrix Set Finset
open PlatypusTraceExpVariational PlatypusBlockEntropy PlatypusUnitaryEntropy PlatypusPauliBlocks
open PlatypusSpectralComposition PlatypusMatrixLogWeights PlatypusLogEuclideanBound
open PlatypusBlockEntropy
open PlatypusFrenkelMidpoint PlatypusBinaryPinchBound PlatypusEntropyShape PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem traceExp_congr {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (he : A=B) :
    (matExp hA).trace.re = (matExp hB).trace.re := by
  subst B
  rfl

theorem entropy_congr {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (he : A=B) :
    matEntropy hA = matEntropy hB := by
  subst B
  rfl

theorem traceExp_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    0 ≤ (matExp hH).trace.re := by
  unfold matExp
  rw [PlatypusGibbsDensity.spectral_trace, Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

theorem exp_log_pd {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    matExp (form_hermitian hA.isHermitian Real.log) = A := by
  unfold matExp
  rw [spectral_comp]
  have he : spectralMatrix hA.isHermitian (Real.exp ∘ Real.log) = spectralMatrix hA.isHermitian id := by
    unfold spectralMatrix
    congr 1
    funext i
    exact Real.exp_log (hA.eigenvalues_pos i)
  rw [he,spectralMatrix_id]

omit [DecidableEq ι] in
theorem conjugate_herm {A U : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (U*A*Uᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hA.eq,mul_assoc]

theorem conjugate_pd {A U : Matrix ι ι ℂ} (hA : A.PosDef) (hu : Uᴴ*U=1) (hu' : U*Uᴴ=1) :
    (U*A*Uᴴ).PosDef := by
  let u : (Matrix ι ι ℂ)ˣ := ⟨U,Uᴴ,hu',hu⟩
  have h : IsUnit U := ⟨u,rfl⟩
  rw [← Matrix.star_eq_conjTranspose,h.posDef_star_right_conjugate_iff]
  exact hA

noncomputable def siteLogAvg {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :=
  let L := spectralMatrix hA Real.log
  midpoint (siteBlocks L false) (siteBlocks L true)

theorem siteLogAvg_herm {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :
    (siteLogAvg hA).IsHermitian := by
  exact smul_hermitian ((siteBlocks_hermitian (form_hermitian hA Real.log) false).add
    (siteBlocks_hermitian (form_hermitian hA Real.log) true)) (1/2)

noncomputable def siteGeom {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian) :=
  (matExp (siteLogAvg_herm hA)).trace.re

/-- The exact quantitative one-site entropy drop in an equiprobable
measurement basis. No tensor induction is assumed in this lemma. -/
theorem local_entropy_budget {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef)
    (ha : A.trace=1) (hhalf : ∀ b, (siteBlocks A b).trace.re=1/2) :
    let hR := fun b => smul_hermitian (siteBlocks_hermitian hA.isHermitian b) 2
    cost (siteGeom hA.isHermitian) ≤
      matEntropy hA.isHermitian-(matEntropy (hR false)+matEntropy (hR true))/2 := by
  dsimp only
  let Z : Matrix (ι × Bool) (ι × Bool) ℂ := zMat
  let X : Matrix (ι × Bool) (ι × Bool) ℂ := xMat
  have hZ : Zᴴ*Z=1 := by dsimp only [Z]; rw [z_star,z_square]
  have hZ' : Z*Zᴴ=1 := by dsimp only [Z]; rw [z_star,z_square]
  have hX : Xᴴ*X=1 := by dsimp only [X]; rw [x_star,x_square]
  have hX' : X*Xᴴ=1 := by dsimp only [X]; rw [x_star,x_square]
  let B := Z*A*Zᴴ
  let hB := conjugate_pd hA hZ hZ'
  let L := spectralMatrix hA.isHermitian Real.log
  let L' := spectralMatrix hB.isHermitian Real.log
  let H := logMid hA.isHermitian hB.isHermitian
  let hH := logMid_hermitian hA.isHermitian hB.isHermitian
  have hLog : L' = Z*L*Zᴴ := spectral_conjugation hA.isHermitian hB.isHermitian _ hZ hZ'
  have hHL : H = midpoint L (Z*L*Zᴴ) := by
    change midpoint L L' = _
    rw [hLog]
  let v := (matExp hH).trace.re / 2
  let u := siteGeom hA.isHermitian
  have hv1 : v ≤ 1/2 := by
    have hc := midpoint_exp_convex (form_hermitian hA.isHermitian Real.log)
      (form_hermitian hB.isHermitian Real.log)
    rw [exp_log_pd hA,exp_log_pd hB,ha,trace_conjugation _ _ hZ,ha] at hc
    change (matExp hH).trace.re ≤ _ at hc
    dsimp only [v]
    norm_num at hc
    linarith
  have huv : u ≤ v := by
    let hHX : (X*H*Xᴴ).IsHermitian := conjugate_herm hH
    let hW := smul_hermitian (hH.add hHX) (1/2)
    have hc := midpoint_exp_convex hH hHX
    have hMI : midpoint H (X*H*Xᴴ) = blockDiagonal (fun _ : Bool => siteLogAvg hA.isHermitian) := by
      rw [hHL]
      exact block_twirl L
    have hb := traceExp_congr hW (block_hermitian _ (fun _ => siteLogAvg_herm hA.isHermitian)) hMI
    rw [block_trace_exp (fun _ : Bool => siteLogAvg hA.isHermitian) (fun _ => siteLogAvg_herm hA.isHermitian), Fintype.sum_bool, Complex.add_re] at hb
    change (matExp hW).trace.re = u+u at hb
    rw [trace_exp_unitary hH hHX hX hX',hb] at hc
    dsimp only [v]
    linarith
  have hu0 : 0 ≤ u := traceExp_nonneg _
  have hcost := cost_monotone
    (show u ∈ Icc (0:ℝ) (1/2) from ⟨hu0,huv.trans hv1⟩)
    (show v ∈ Icc (0:ℝ) (1/2) from ⟨hu0.trans huv,hv1⟩) huv
  have hpin := pinched_entropy_cost hA hB hZ hZ' ha
  dsimp only at hpin
  have hblock : matEntropy (midpoint_psd hA.posSemidef hB.posSemidef).isHermitian =
      matEntropy (siteBlocks_hermitian hA.isHermitian false) +
        matEntropy (siteBlocks_hermitian hA.isHermitian true) := by
    have he := entropy_congr (midpoint_psd hA.posSemidef hB.posSemidef).isHermitian
      (block_hermitian _ (siteBlocks_hermitian hA.isHermitian)) (zpinch_eq_blocks A)
    rw [block_entropy (siteBlocks A) (siteBlocks_hermitian hA.isHermitian),Fintype.sum_bool] at he
    exact he.trans (add_comm _ _)
  have hS (b : Bool) := entropy_scale (siteBlocks_hermitian hA.isHermitian b)
    (by norm_num : 0 < (2:ℝ))
  rw [hblock] at hpin
  have hf := hS false
  have ht := hS true
  rw [hhalf false] at hf
  rw [hhalf true] at ht
  change _ + cost v ≤ _ at hpin
  change cost u ≤ _
  linarith

#print axioms local_entropy_budget
end PlatypusOneSiteBudget
