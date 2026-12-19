module
public import PlatypusComplementBasis
public import PlatypusAnyBasisBudget

@[expose] public section
namespace PlatypusConcreteBudget
open Matrix PlatypusPauliBlocks PlatypusOneSiteBudget PlatypusFrenkelMidpoint
open PlatypusTraceExpVariational PlatypusGibbsDensity PlatypusUnitaryEntropy
open PlatypusBlockEntropy PlatypusSpectralComposition PlatypusDiagonalFunctional
open PlatypusInertiaResolvent PlatypusSurvivingBlocks PlatypusTwoSiteTransport
open PlatypusMatrixLogWeights PlatypusLogEuclideanBound
open PlatypusComplementBasis PlatypusAnyBasisBudget
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem siteGeom_domain {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.PosDef) (ha : A.trace = 1) :
    siteGeom hA.isHermitian ∈ Set.Icc (0:ℝ) (1/2) := by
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
  exact ⟨hu0,huv.trans hv1⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_reindex (A : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (A.submatrix e e).trace = A.trace := by
  simpa only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply] using
    e.bijective.sum_comp (fun i => A i i)

theorem entropy_reindex {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (e : κ ≃ ι) (hB : (A.submatrix e e).IsHermitian) : matEntropy hB = matEntropy hA := by
  unfold matEntropy
  rw [spectral_reindex hA e hB, submatrix_mul_equiv, trace_reindex]

theorem siteGeom_reindex_rest (e : κ ≃ ι) {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.IsHermitian) (hB : (A.submatrix (e.prodCongr (Equiv.refl Bool))
      (e.prodCongr (Equiv.refl Bool))).IsHermitian) :
    siteGeom hB = siteGeom hA := by
  let E := e.prodCongr (Equiv.refl Bool)
  have he : siteLogAvg hB = (siteLogAvg hA).submatrix e e := by
    unfold siteLogAvg
    rw [spectral_reindex hA E hB]
    rfl
  let hC : ((siteLogAvg hA).submatrix e e).IsHermitian :=
    he ▸ siteLogAvg_herm hB
  unfold siteGeom
  rw [traceExp_congr _ hC he]
  unfold matExp
  rw [spectral_reindex (siteLogAvg_herm hA) e hC, trace_reindex]

def Config (n : ℕ) := Fin n → Bool
instance (n : ℕ) : Fintype (Config n) := inferInstanceAs (Fintype (Fin n → Bool))
instance (n : ℕ) : DecidableEq (Config n) := inferInstanceAs (DecidableEq (Fin n → Bool))
instance (n : ℕ) : Nonempty (Config n) := ⟨fun _ => false⟩

def pack {n : ℕ} (i : Fin (n+1)) : (Config n × Bool) ≃ Config (n+1) :=
  (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => Bool) i)

theorem pack_apply {n : ℕ} (i : Fin (n+1)) (p : Config n × Bool) :
    pack i p = i.insertNth p.2 p.1 := rfl

theorem pack_zero {n : ℕ} (f : Config n) (b : Bool) :
    pack (0 : Fin (n+1)) (f,b) = Fin.cons b f := Fin.insertNth_zero' b f

def twoPack {n : ℕ} (j : Fin (n+1)) : ((Config n × Bool) × Bool) ≃ (Config (n+1) × Bool) :=
  swapSites.trans ((pack j).prodCongr (Equiv.refl Bool))

theorem packing_coherence {n : ℕ} (j : Fin (n+1)) (f : Config n) (s t : Bool) :
    pack (0 : Fin (n+2)) (twoPack j ((f,s),t)) =
      pack j.succ (pack (0 : Fin (n+1)) (f,s),t) := by
  change pack 0 (pack j (f,t),s) = _
  rw [pack_zero, pack_zero, pack_apply, pack_apply]
  exact (Fin.insertNth_succ_cons j t s f).symm

#print axioms siteGeom_domain
#print axioms packing_coherence
end PlatypusConcreteBudget
