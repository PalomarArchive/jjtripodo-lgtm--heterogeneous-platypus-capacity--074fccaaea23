module
public import PlatypusBlockLogShift
@[expose] public section
namespace PlatypusSmoothEnvironment
open Finset
variable {ι : Type*} [Fintype ι]
noncomputable def smooth (p δ d : ℝ) : ℝ := (p + δ / d) / (1 + δ)

theorem smooth_pos {p δ d : ℝ} (hp : 0 ≤ p) (hδ : 0 < δ) (hd : 0 < d) :
    0 < smooth p δ d := by
  unfold smooth
  exact div_pos (add_pos_of_nonneg_of_pos hp (div_pos hδ hd)) (by linarith)

theorem smooth_sum (p : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hd : 0 < (Fintype.card ι : ℝ)) (hp : ∑ i, p i = 1) :
    ∑ i, smooth (p i) δ (Fintype.card ι : ℝ) = 1 := by
  unfold smooth
  rw [← sum_div, sum_add_distrib, hp, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ δ hd.ne']
  exact div_self (by linarith)

theorem weighted_log (p δ d : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) (hd : 0 < d) :
    p * Real.log p ≤ p * Real.log (smooth p δ d) + p * δ := by
  rcases hp.eq_or_lt with he | hp'
  · simp [← he]
  have hx : 0 < p / (1 + δ) := div_pos hp' (by linarith)
  have hle : p / (1 + δ) ≤ smooth p δ d := by
    unfold smooth
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (div_nonneg hδ.le hd.le)) (by linarith)
  have hl := Real.strictMonoOn_log.monotoneOn hx (smooth_pos hp hδ hd) hle
  rw [Real.log_div hp'.ne' (by linarith : 1 + δ ≠ 0)] at hl
  have hb : Real.log (1 + δ) ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)
    linarith
  have hfinal : Real.log p ≤ Real.log (smooth p δ d) + δ := by linarith
  exact (mul_le_mul_of_nonneg_left hfinal hp).trans_eq (mul_add ..)

theorem negative_entropy_le_smoothed (p : ι → ℝ) (δ d : ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (hδ : 0 < δ) (hd : 0 < d) :
    (∑ i, p i * Real.log (p i)) ≤ (∑ i, p i * Real.log (smooth (p i) δ d)) + δ := by
  calc
    _ ≤ ∑ i, (p i * Real.log (smooth (p i) δ d) + p i * δ) :=
      sum_le_sum fun i _ => weighted_log (p i) δ d (hp₀ i) hδ hd
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hp, one_mul]

open Matrix PlatypusSpectralComposition PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusGibbsDensity
open scoped ComplexOrder
variable [DecidableEq ι] [Nonempty ι]

theorem matrix_smooth_witness {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (htr : A.trace.re = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : Matrix ι ι ℂ) (hH : H.IsHermitian),
      (matExp hH).trace.re = 1 ∧ -matEntropy hA.isHermitian ≤ (A * H).trace.re + δ := by
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card ι)
  let f := fun x => Real.log (smooth x δ d)
  let B := hA.isHermitian
  let H := spectralMatrix B f
  have hH : H.IsHermitian := form_hermitian B f
  have hp : ∑ i, B.eigenvalues i = 1 := by
    simpa only [spectralMatrix_id, id_eq, htr, Complex.re_sum, Complex.ofReal_re] using (congrArg Complex.re (spectral_trace B id)).symm
  have tr_pair (g : ℝ → ℝ) :
      (A * spectralMatrix B g).trace.re = ∑ i, B.eigenvalues i * g (B.eigenvalues i) := by
    calc
      _ = (spectralMatrix B id * spectralMatrix B g).trace.re := by rw [spectralMatrix_id]
      _ = _ := by rw [spectralMatrix_mul, spectral_trace, Complex.re_sum]; simp only [Complex.ofReal_re, id_eq]
  refine ⟨H, hH, ?_, ?_⟩
  · unfold matExp
    rw [spectral_comp B f Real.exp hH, spectral_trace]
    have hcomp (i : ι) : (Real.exp ∘ f) (B.eigenvalues i) =
        smooth (B.eigenvalues i) δ d := Real.exp_log (smooth_pos (hA.eigenvalues_nonneg i) hδ hd)
    simp only [hcomp, Complex.re_sum, Complex.ofReal_re]
    exact smooth_sum _ δ hδ hd hp
  · unfold matEntropy
    rw [neg_neg, tr_pair, show H = spectralMatrix B f by rfl, tr_pair]
    exact negative_entropy_le_smoothed _ δ d hA.eigenvalues_nonneg hp hδ hd

#print axioms matrix_smooth_witness
end PlatypusSmoothEnvironment
