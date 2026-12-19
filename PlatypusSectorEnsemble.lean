module
public import PlatypusSectorConverse

@[expose] public section
namespace PlatypusSectorEnsemble
set_option maxHeartbeats 2000000
open Matrix Finset PlatypusSectorAverage PlatypusConcreteBudget
open PlatypusBlockEntropy PlatypusTraceExpVariational PlatypusSectorConverse
open PlatypusOptimizerSpectrum PlatypusMarkedSums
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def blockFiber (A : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) : Matrix ι ι ℂ :=
  fun i j => A (i,k) (j,k)

omit [DecidableEq ι] in
theorem fiber_mul (W : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) :
    blockFiber (blockDiagonal (fun _ : κ => W) * M) k = W * blockFiber M k := by
  ext i j
  simp only [blockFiber, Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  simp [blockDiagonal_apply]

omit [DecidableEq ι] [DecidableEq κ] in
theorem trace_fiber (M : Matrix (ι × κ) (ι × κ) ℂ) :
    M.trace = ∑ k, (blockFiber M k).trace := by
  simp only [Matrix.trace,Matrix.diag,blockFiber,Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem normalized_lift_pair (W : Matrix ι ι ℂ) (M : Matrix (ι × κ) (ι × κ) ℂ) :
    (blockDiagonal (fun _ : κ => ((Fintype.card κ : ℂ)⁻¹) • W) * M).trace =
      (W * (((Fintype.card κ : ℂ)⁻¹) • ∑ k, blockFiber M k)).trace := by
  rw [trace_fiber]
  simp only [fiber_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,
    Matrix.trace_sum,smul_eq_mul,Finset.mul_sum]

omit [DecidableEq ι] in
theorem block_const_psd {W : Matrix ι ι ℂ} (hW : W.PosSemidef) :
    (blockDiagonal (fun _ : κ => W)).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨block_hermitian _ (fun _ => hW.isHermitian), ?_⟩
  intro x
  let xk (k : κ) : ι → ℂ := fun i => x (i,k)
  have hf (k : κ) (i : ι) :
      (blockDiagonal (fun _ : κ => W) *ᵥ x) (i,k) = (W *ᵥ xk k) i := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    simp [xk,blockDiagonal_apply]
  have he : star x ⬝ᵥ (blockDiagonal (fun _ : κ => W) *ᵥ x) =
      ∑ k, star (xk k) ⬝ᵥ (W *ᵥ xk k) := by
    simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,hf,xk]
    exact Finset.sum_comm
  rw [he]
  exact Finset.sum_nonneg (fun k _ => hW.dotProduct_mulVec_nonneg (xk k))

variable {α : Type*} [DecidableEq α]

noncomputable def liftDensity {S U : Finset α} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) : Matrix (Spin U) (Spin U) ℂ :=
  let e := splitSpin hs
  (blockDiagonal (fun _ : Spin (U \ S) => (Fintype.card (Spin (U \ S)) : ℂ)⁻¹ • ω)).submatrix
    e.symm e.symm

theorem liftDensity_psd {S U : Finset α} (hs : S ⊆ U)
    {ω : Matrix (Spin S) (Spin S) ℂ} (hω : ω.PosSemidef) :
    (liftDensity hs ω).PosSemidef := by
  unfold liftDensity
  apply PosSemidef.submatrix
  apply block_const_psd
  apply hω.smul
  exact inv_nonneg.mpr (by norm_num)

theorem liftDensity_trace {S U : Finset α} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) :
    (liftDensity hs ω).trace = ω.trace := by
  unfold liftDensity
  rw [trace_reindex, trace_blockDiagonal]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Matrix.trace_smul,smul_eq_mul]
  have h : (Fintype.card (Spin (U \ S)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spin (U \ S))).ne'
  rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

theorem liftDensity_pair {S U : Finset α} (hs : S ⊆ U)
    (ω : Matrix (Spin S) (Spin S) ℂ) (H : Matrix (Spin U) (Spin U) ℂ) :
    (liftDensity hs ω * H).trace = (ω * sectorAverage (S := S) (U := U) H).trace := by
  let e := splitSpin hs
  let Z := H.submatrix e e
  let Y := blockDiagonal (fun _ : Spin (U \ S) => (Fintype.card (Spin (U \ S)) : ℂ)⁻¹ • ω)
  have hh : H = Z.submatrix e.symm e.symm := by
    ext a b
    change H a b = H (e (e.symm a)) (e (e.symm b))
    rw [e.apply_symm_apply,e.apply_symm_apply]
  have he : (((Fintype.card (Spin (U \ S)) : ℂ)⁻¹) • ∑ k, blockFiber Z k) = sectorAverage (S := S) (U := U) H := by
    ext a b
    simp only [Matrix.smul_apply, Matrix.sum_apply, blockFiber,
      smul_eq_mul,sectorAverage, div_eq_mul_inv]
    change _ * (∑ k, H (amalgam a k) (amalgam b k)) =
      (∑ k, H (amalgam a k) (amalgam b k)) * _
    exact mul_comm _ _
  calc
    (liftDensity hs ω * H).trace = (Y * Z).trace := by
      change (Y.submatrix e.symm e.symm * H).trace = _
      conv_lhs => rw [hh,submatrix_mul_equiv,trace_reindex]
    _ = _ := (normalized_lift_pair ω Z).trans (congrArg (fun M => (ω*M).trace) he)

variable [Fintype α]

noncomputable def mixture (p : Finset α → ℝ)
    (ω : ∀ S : Finset α, Matrix (Spin S) (Spin S) ℂ) :
    Matrix (Spin (Finset.univ : Finset α)) (Spin (Finset.univ : Finset α)) ℂ :=
  ∑ S : Finset α, (p S : ℂ) • liftDensity (U := (Finset.univ : Finset α)) (Finset.subset_univ S) (ω S)

theorem mixture_psd (p : Finset α → ℝ) (hp : ∀ S, 0 ≤ p S)
    (ω : ∀ S : Finset α, Matrix (Spin S) (Spin S) ℂ) (hω : ∀ S, (ω S).PosSemidef) :
    (mixture p ω).PosSemidef := by
  unfold mixture
  apply Matrix.posSemidef_sum
  intro S _
  apply (liftDensity_psd _ (hω S)).smul
  simpa using hp S

theorem mixture_trace (p : Finset α → ℝ) (hp : ∑ S, p S = 1)
    (ω : ∀ S : Finset α, Matrix (Spin S) (Spin S) ℂ) (hω : ∀ S, (ω S).trace.re = 1) :
    (mixture p ω).trace.re = 1 := by
  unfold mixture
  simp [Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,
    liftDensity_trace, hω, hp]

theorem mixture_pair (p : Finset α → ℝ)
    (ω : ∀ S : Finset α, Matrix (Spin S) (Spin S) ℂ)
    (H : Matrix (Spin (Finset.univ : Finset α)) (Spin (Finset.univ : Finset α)) ℂ) :
    (mixture p ω*H).trace.re = ∑ S, p S*(ω S * sectorAverage (S := S) H).trace.re := by
  unfold mixture
  simp [Finset.sum_mul,Matrix.trace_sum,Matrix.trace_smul,Complex.re_sum,
    liftDensity_pair]

theorem mixture_converse (p : Finset α → ℝ) (hp : ∀ S, 0 ≤ p S) (hp1 : ∑ S, p S = 1)
    (ω : ∀ S : Finset α, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1) :
    (∑ S : Finset α, p S*((miss S : ℝ)*Real.log 2 - Real.log (p S))) -
        matEntropy (mixture_psd p hp ω hω).isHermitian ≤ (Fintype.card α : ℝ) * Real.log phi :=
  erasure_ensemble_converse p hp hp1 ω hω hω1
    (mixture_psd p hp ω hω) (mixture_trace p hp1 ω hω1) (mixture_pair p ω)

#print axioms mixture_converse
end PlatypusSectorEnsemble
