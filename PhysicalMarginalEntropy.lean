module


public import PhysicalGibbsCompression
public import PlatypusFixedPinchDPI
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix PlatypusPauliBlocks PlatypusSpectralComposition PlatypusFrenkelMidpoint
open PlatypusMatrixLogWeights PlatypusBlockEntropy PlatypusDiagonalFunctional PlatypusUnitaryEntropy
open PlatypusTraceExpVariational PlatypusFrenkelEntropy PlatypusFixedPinchDPI
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def marginalSite (M : Matrix (ι × Bool) (ι × Bool) ℂ) : Matrix Bool Bool ℂ :=
  fun a b => ∑ i, M (i,a) (i,b)

def spreadSite (K : Matrix Bool Bool ℂ) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (blockDiagonal (fun _ : ι => K)).submatrix Prod.swap Prod.swap

omit [Nonempty ι] [DecidableEq ι] in
theorem marginalSite_trace (M : Matrix (ι × Bool) (ι × Bool) ℂ) :
    (marginalSite M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, marginalSite, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Nonempty ι] in
theorem marginalSite_pair (M : Matrix (ι × Bool) (ι × Bool) ℂ) (K : Matrix Bool Bool ℂ) :
    (M * spreadSite K).trace = (marginalSite M * K).trace := by
  have hterm (i : ι) (b : Bool) : (M * spreadSite K : Matrix (ι × Bool) (ι × Bool) ℂ) (i,b) (i,b) =
      ∑ c : Bool, M (i,b) (i,c) * K c b := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, spreadSite, Matrix.submatrix_apply,
      Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    rw [Finset.sum_comm]
    simp [mul_ite]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hterm, Matrix.mul_apply, marginalSite,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_comm

omit [Nonempty ι] [DecidableEq ι] in
private theorem marginalSite_quad (M : Matrix (ι × Bool) (ι × Bool) ℂ) (z : Bool → ℂ) :
    qForm (marginalSite M) z =
      ∑ i : ι, qForm (M.submatrix (fun b => (i,b)) (fun b => (i,b))) z := by
  simp only [qForm, marginalSite, Finset.mul_sum, Finset.sum_mul, Matrix.submatrix_apply]
  conv_lhs => arg 2; intro b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem marginalSite_posDef (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    (marginalSite M).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext a b
    simp [Matrix.conjTranspose_apply, marginalSite, star_sum, hM.isHermitian.apply]
  · intro z hz
    have qEq (K : Matrix Bool Bool ℂ) : qForm K z = star z ⬝ᵥ (K *ᵥ z) := by
      simp only [qForm, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, Pi.star_apply]
    rw [← qEq, marginalSite_quad]
    exact Finset.sum_pos (fun i _ => by
      rw [qEq]
      have hU : Function.Injective (fun b : Bool => (i,b)) := fun _ _ h => congrArg Prod.snd h
      exact (hM.submatrix hU).dotProduct_mulVec_pos hz) Finset.univ_nonempty

omit [Nonempty ι] in
theorem spreadSite_posDef (K : Matrix Bool Bool ℂ) (hK : K.PosDef) : (spreadSite (ι := ι) K).PosDef := by
  have hb : (Matrix.blockDiagonal (fun _ : ι => K)).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact block_hermitian _ (fun _ => hK.isHermitian)
    · intro z hz
      have hs : star z ⬝ᵥ (Matrix.blockDiagonal (fun _ : ι => K) *ᵥ z) =
          ∑ i : ι, star (fun b => z (b,i)) ⬝ᵥ (K *ᵥ (fun b => z (b,i))) := by
        have hterm (b : Bool) (i : ι) :
            (Matrix.blockDiagonal (fun _ : ι => K) *ᵥ z : Bool × ι → ℂ) (b,i) =
              (K *ᵥ (fun c : Bool => z (c,i)) : Bool → ℂ) b := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hterm]
        exact Finset.sum_comm
      rw [hs]
      have hn : ∃ i : ι, (fun b => z (b,i)) ≠ 0 := by
        by_contra! hp
        apply hz
        ext ⟨b,i⟩
        exact congrFun (hp i) b
      exact Finset.sum_pos' (fun i _ => hK.posSemidef.dotProduct_mulVec_nonneg _) (by
        obtain ⟨i, hi⟩ := hn
        exact ⟨i, Finset.mem_univ _, hK.dotProduct_mulVec_pos hi⟩)
  exact hb.submatrix Prod.swap_injective

-- Replays the pinned symmetric library's spectral_reindex in a lower import closure.
omit [Nonempty ι] in
private theorem spectral_reindex_lab {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : κ ≃ ι)
    (hB : (A.submatrix e e).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix hB f = (spectralMatrix hA f).submatrix e e := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V := U.submatrix e e
  have hu : Uᴴ * U = 1 := star_left hA
  have hu' : U * Uᴴ = 1 := star_right hA
  have hv : Vᴴ * V = 1 := by
    change Uᴴ.submatrix e e * U.submatrix e e = 1
    rw [submatrix_mul_equiv, hu, submatrix_one_equiv]
  have hv' : V * Vᴴ = 1 := by
    change U.submatrix e e * Uᴴ.submatrix e e = 1
    rw [submatrix_mul_equiv, hu', submatrix_one_equiv]
  have hz (g : ℝ → ℝ) : rd (g ∘ hA.eigenvalues ∘ e) = (rd (g ∘ hA.eigenvalues)).submatrix e e := by
    symm
    exact submatrix_diagonal_equiv _ e
  have he : A.submatrix e e = V * rd (hA.eigenvalues ∘ e) * Vᴴ := by
    conv_lhs => rw [← spectralMatrix_id hA, form_eq hA id]
    change (U * rd (id ∘ hA.eigenvalues) * Uᴴ).submatrix e e =
      U.submatrix e e * rd (id ∘ hA.eigenvalues ∘ e) * Uᴴ.submatrix e e
    rw [hz, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [spectral_of_form hB _ f he hv hv', form_eq hA f]
  change U.submatrix e e * rd (f ∘ hA.eigenvalues ∘ e) * Uᴴ.submatrix e e = _
  rw [hz, submatrix_mul_equiv, submatrix_mul_equiv]

omit [Nonempty ι] in
theorem spreadSite_spectral (K : Matrix Bool Bool ℂ) (hK : K.PosDef) (f : ℝ → ℝ) :
    spectralMatrix (spreadSite_posDef (ι := ι) K hK).isHermitian f =
      spreadSite (spectralMatrix hK.isHermitian f) := by
  have hs := spectral_reindex_lab (block_hermitian (fun _ : ι => K) (fun _ => hK.isHermitian))
    (Equiv.prodComm ι Bool) (spreadSite_posDef (ι := ι) K hK).isHermitian f
  rw [spectral_block (fun _ : ι => K) (fun _ => hK.isHermitian)] at hs
  exact hs


open PlatypusInertiaResolvent PlatypusUnitaryPinchDPI PlatypusOneSiteBudget

omit [Nonempty ι] [DecidableEq ι] in
theorem marginal_diag_re (M : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) :
    (marginalSite M b b).re = (siteBlocks M b).trace.re := rfl

omit [Nonempty ι] [Fintype ι] in
theorem spreadSite_scalar (c : ℂ) :
    spreadSite (ι := ι) (c • (1 : Matrix Bool Bool ℂ)) =
      c • (1 : Matrix (ι × Bool) (ι × Bool) ℂ) := by
  ext ⟨i,b⟩ ⟨j,d⟩
  by_cases h : i = j <;> by_cases hd : b = d <;>
    simp [spreadSite, Matrix.blockDiagonal_apply, h, hd]

theorem balanced_ref_pinch (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef)
    (hhalf : ∀ b, (siteBlocks M b).trace.re = 1/2) :
    midpoint (spreadSite (marginalSite M))
      (zMat * spreadSite (marginalSite M) * zMatᴴ) =
        ((1/2 : ℝ) : ℂ) • (1 : Matrix (ι × Bool) (ι × Bool) ℂ) := by
  rw [zpinch_eq_blocks]
  have hd b : marginalSite M b b = ((1/2 : ℝ) : ℂ) := by
    have hh := (Complex.pos_iff.mp ((marginalSite_posDef M hM).diag_pos (i := b))).2
    exact Complex.ext (hhalf b) hh.symm
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases hij : i = j <;> by_cases hbc : b = c <;>
    simp [spreadSite, Matrix.blockDiagonal_apply, siteBlocks, hij, hbc, hd]

theorem entropyDrop_le_marginal
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) (hm : M.trace = 1)
    (hhalf : ∀ b, (siteBlocks M b).trace.re = 1/2) :
    let hR := fun b => smul_hermitian (siteBlocks_hermitian hM.isHermitian b) 2
    matEntropy hM.isHermitian - (matEntropy (hR false) + matEntropy (hR true))/2 ≤
      matEntropy (marginalSite_posDef M hM).isHermitian := by
  let hR := fun b => smul_hermitian (siteBlocks_hermitian hM.isHermitian b) 2
  let R := marginalSite M
  have hR' : R.PosDef := marginalSite_posDef M hM
  let B := spreadSite (ι := ι) R
  have hB : B.PosDef := spreadSite_posDef R hR'
  let Z : Matrix (ι × Bool) (ι × Bool) ℂ := zMat
  have hZ : Zᴴ * Z = 1 := by change zMatᴴ * zMat = 1; rw [z_star, z_square]
  let A' := midpoint M (Z*M*Zᴴ)
  let B' := midpoint B (Z*B*Zᴴ)
  have hA' : A'.PosDef := positive_pinch hM hZ
  have hB' : B'.PosDef := positive_pinch hB hZ
  have hDPI := relativeEntropy_unitary_pinch hZ hM.posSemidef hB.posSemidef
    hA'.posSemidef hB'.posSemidef
    (fun i hi => False.elim ((hB.eigenvalues_pos i).ne' hi))
    (fun i hi => False.elim ((hB'.eigenvalues_pos i).ne' hi))
  change entropyDifference A' B' hA'.isHermitian hB'.isHermitian ≤
    entropyDifference M B hM.isHermitian hB.isHermitian at hDPI
  have hbefore : entropyDifference M B hM.isHermitian hB.isHermitian =
      matEntropy hR'.isHermitian - matEntropy hM.isHermitian := by
    unfold entropyDifference matEntropy
    rw [show spectralMatrix hB.isHermitian Real.log =
      spreadSite (spectralMatrix hR'.isHermitian Real.log) from spreadSite_spectral R hR' _,
      marginalSite_pair]
    ring
  have hhalfB : B' = ((1/2 : ℝ) : ℂ) • 1 := balanced_ref_pinch M hM hhalf
  have hlogB : spectralMatrix hB'.isHermitian Real.log = (Real.log (1/2) : ℂ) • 1 := by
    have hdiag : B' = rd (fun _ => (1/2 : ℝ)) := by
      rw [hhalfB]
      ext i j
      by_cases h : i = j <;> simp [rd, h]
    have hs : ∀ h : B'.IsHermitian,
        spectralMatrix h Real.log = (Real.log (1/2) : ℂ) • 1 := by
      rw [hdiag]
      intro h
      rw [spectral_diagonal]
      ext i j
      by_cases hi : i = j <;> simp [rd, hi]
    exact hs _
  have ht : A'.trace = 1 := by
    change (midpoint M (Z*M*Zᴴ)).trace = 1
    rw [pinch_trace Z M hZ, hm]
  have hS : matEntropy hA'.isHermitian =
      (matEntropy (hR false) + matEntropy (hR true)) / 2 + Real.log 2 := by
    have he := entropy_congr hA'.isHermitian
      (block_hermitian _ (siteBlocks_hermitian hM.isHermitian)) (zpinch_eq_blocks M)
    rw [block_entropy (siteBlocks M) (siteBlocks_hermitian hM.isHermitian), Fintype.sum_bool] at he
    have hf := entropy_scale (siteBlocks_hermitian hM.isHermitian false) (by norm_num : (0:ℝ) < 2)
    have hg := entropy_scale (siteBlocks_hermitian hM.isHermitian true) (by norm_num : (0:ℝ) < 2)
    rw [hhalf false] at hf
    rw [hhalf true] at hg
    change matEntropy (hR false) = _ at hf
    change matEntropy (hR true) = _ at hg
    linarith
  have hafter : entropyDifference A' B' hA'.isHermitian hB'.isHermitian =
      -(matEntropy (hR false) + matEntropy (hR true))/2 := by
    unfold entropyDifference
    rw [hlogB, Matrix.mul_smul, mul_one, Matrix.trace_smul, ht, smul_eq_mul, mul_one, Complex.ofReal_re]
    rw [one_div, Real.log_inv]
    change -(A' * spectralMatrix hA'.isHermitian Real.log).trace.re =
      (matEntropy (hR false) + matEntropy (hR true)) / 2 + Real.log 2 at hS
    linarith
  rw [hbefore, hafter] at hDPI
  linarith


end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.marginalSite_pair
#print axioms HeterogeneousPlatypus.marginalSite_posDef
#print axioms HeterogeneousPlatypus.spreadSite_posDef
#print axioms HeterogeneousPlatypus.spreadSite_spectral

#print axioms HeterogeneousPlatypus.entropyDrop_le_marginal
