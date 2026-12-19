module
public import PlatypusTraceExpVariational

@[expose] public section
namespace PlatypusGibbsDensity
open Set Matrix
open PlatypusMatrixLogWeights PlatypusSpectralComposition PlatypusDiagonalFunctional
open PlatypusTraceExpVariational PlatypusHockeyTriangle PlatypusFrenkelEntropy
open PlatypusInertiaResolvent PlatypusHockeyScaling
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    (spectralMatrix hH f).trace = ∑ i, (f (hH.eigenvalues i) : ℂ) := by
  rw [form_eq, Matrix.trace_mul_comm, ← mul_assoc, star_left,one_mul,rd_trace]
  rfl

theorem z_positive [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    0 < (matExp hH).trace.re := by
  unfold matExp
  rw [spectral_trace,Complex.re_sum]
  simp only [Complex.ofReal_re]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

theorem exp_shift {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ)
    (hK : (H+(c:ℂ) • 1).IsHermitian) :
    matExp hK = (Real.exp c : ℂ) • matExp hH := by
  have he : spectralMatrix hH (fun x => x+c) = H+(c:ℂ) • 1 := by
    change spectralMatrix hH (fun x => id x + (fun _ : ℝ => c) x) = _
    rw [spectralMatrix_add,spectralMatrix_id,spectralMatrix_const]
  let h' : (spectralMatrix hH (fun x => x+c)).IsHermitian := he.symm ▸ hK
  have hs : (⟨_,h'⟩ : { M : Matrix ι ι ℂ // M.IsHermitian }) = ⟨_,hK⟩ := Subtype.ext he
  have hh := congrArg (fun (x : { M : Matrix ι ι ℂ // M.IsHermitian }) => matExp x.2) hs
  change matExp h' = matExp hK at hh
  rw [← hh]
  unfold matExp
  rw [spectral_comp hH (fun x => x+c) Real.exp h']
  change spectralMatrix hH (fun x => Real.exp (x+c)) = _
  simp only [Real.exp_add]
  rw [← spectralMatrix_mul hH Real.exp (fun _ => Real.exp c),spectralMatrix_const, Matrix.mul_smul,
    mul_one]

noncomputable def gibbs [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :=
  matExp (hH.add (smul_hermitian Matrix.isHermitian_one (-(Real.log (matExp hH).trace.re))))

theorem gibbs_pd [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : (gibbs hH).PosDef :=
  matExp_pd _

theorem gibbs_trace [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (gibbs hH).trace = 1 := by
  have hz := z_positive hH
  have hreal : ((matExp hH).trace.re : ℂ) = (matExp hH).trace := by
    unfold matExp
    rw [spectral_trace,Complex.re_sum,Complex.ofReal_sum]
    simp only [Complex.ofReal_re]
  unfold gibbs
  rw [exp_shift hH,Matrix.trace_smul,smul_eq_mul,Real.exp_neg,Real.exp_log hz,
    Complex.ofReal_inv,hreal, inv_mul_cancel₀]
  exact (by rw [← hreal]; exact_mod_cast hz.ne')

theorem gibbs_log [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    spectralMatrix (gibbs_pd hH).isHermitian Real.log =
      H - (Real.log (matExp hH).trace.re : ℂ) • (1 : Matrix ι ι ℂ) := by
  change spectralMatrix (matExp_pd _).isHermitian Real.log = _
  rw [matExp_log]
  push_cast
  rw [neg_smul, sub_eq_add_neg]

theorem gibbs_inequality [Nonempty ι] {H A : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hA : A.PosSemidef) (ha : A.trace = 1) :
    (A * H).trace.re + matEntropy hA.isHermitian ≤ Real.log (matExp hH).trace.re := by
  have h := relEntropy_nonneg hA (gibbs_pd hH)
  unfold relEntropy entropyDifference at h
  rw [gibbs_log, ha, gibbs_trace, mul_sub, Matrix.mul_smul, mul_one, Matrix.trace_sub,
    Matrix.trace_smul,ha,smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re] at h
  unfold matEntropy
  linarith

theorem gibbs_attain [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (gibbs hH * H).trace.re + matEntropy (gibbs_pd hH).isHermitian =
      Real.log (matExp hH).trace.re := by
  unfold matEntropy
  rw [gibbs_log, mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,Matrix.trace_smul,
    gibbs_trace,smul_eq_mul,mul_one,Complex.sub_re,Complex.ofReal_re]
  ring

#print axioms gibbs_inequality
#print axioms gibbs_attain
end PlatypusGibbsDensity
