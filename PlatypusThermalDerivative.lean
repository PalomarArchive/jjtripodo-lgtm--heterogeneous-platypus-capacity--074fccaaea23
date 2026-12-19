module
public import PlatypusTensorBudget
public import PlatypusSchattenEndpoint
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
namespace PlatypusThermalDerivative
open Matrix Finset
open PlatypusGibbsDensity PlatypusMatrixLogWeights PlatypusSpectralComposition
open PlatypusBlockEntropy PlatypusTraceExpVariational PlatypusSchattenEndpoint
open PlatypusInertiaResolvent
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [DecidableEq ι] [Nonempty ι] in
noncomputable def z (a : ι → ℝ) (r : ℝ) := ∑ i, Real.exp (a i/r)

omit [DecidableEq ι] in
theorem z_pos (a : ι → ℝ) (r : ℝ) : 0 < z a r :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

omit [DecidableEq ι] [Nonempty ι] in
theorem z_derivative (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (z a) (∑ i, Real.exp (a i/r) * (-a i/r^2)) r := by
  unfold z
  apply HasDerivAt.fun_sum
  intro i _
  have hv := (hasDerivAt_const r (a i)).div (hasDerivAt_id r) hr.ne'
  have hd := hv.exp
  simpa [mul_comm] using hd

omit [DecidableEq ι] in
theorem logSoft_derivative (a : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => r * Real.log (z a r))
      (Real.log (z a r) - (∑ i, Real.exp (a i/r) * (a i/r)) / z a r) r := by
  have hh := (hasDerivAt_id r).mul ((z_derivative a hr).log (z_pos a r).ne')
  change HasDerivAt (fun s => s * Real.log (z a s)) _ r at hh
  convert hh using 1
  have ht : r * (∑ i, Real.exp (a i/r) * (-a i/r^2)) =
        -(∑ i, Real.exp (a i/r) * (a i/r)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr.ne']
  rw [one_mul, id_eq, ← mul_div_assoc,ht]
  ring

omit [Nonempty ι] in
theorem scaled_exp_trace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    (matExp (smul_hermitian hH (1/r))).trace.re = z hH.eigenvalues r := by
  unfold matExp z
  rw [scalar_matrix_spectral hH, spectral_trace hH, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_re]
  congr 1
  ring

theorem gibbs_energy_formula {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    let B := smul_hermitian hH (1/r)
    (gibbs B * (((1/r : ℝ) : ℂ) • H)).trace.re =
      (∑ i, Real.exp (hH.eigenvalues i/r) * (hH.eigenvalues i/r)) / z hH.eigenvalues r := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  change (gibbs B * (((1/r : ℝ) : ℂ) • H)).trace.re = _
  have hG : gibbs B = (Real.exp (-Real.log (matExp B).trace.re) : ℂ) • matExp B := by
    unfold gibbs
    exact exp_shift B _ _
  rw [hG, scaled_exp_trace hH, Real.exp_neg, Real.exp_log (z_pos _ _),
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hM : (matExp B * (((1/r : ℝ) : ℂ) • H)).trace.re =
      ∑ i, Real.exp (hH.eigenvalues i/r) * (hH.eigenvalues i/r) := by
    unfold matExp B
    rw [scalar_matrix_spectral hH]
    have hS : spectralMatrix hH (fun x => 1/r*x) = ((1/r : ℝ) : ℂ) • H := by
      change spectralMatrix hH (fun x => (fun _ : ℝ => 1/r) x * id x) = _
      rw [← spectralMatrix_mul hH (fun _ : ℝ => 1/r) id, spectralMatrix_const, spectralMatrix_id, Matrix.smul_mul, one_mul]
    rw [← hS, spectralMatrix_mul hH (fun x => Real.exp (1/r*x)) (fun x => 1/r*x),
      spectral_trace hH, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_re]
    rw [show 1 / r * hH.eigenvalues i = hH.eigenvalues i / r by ring]
  rw [hM,div_eq_mul_inv,mul_comm]

theorem entropy_derivative {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {r : ℝ} (hr : 0 < r) :
    let B := smul_hermitian hH (1/r)
    HasDerivAt (fun r => r * Real.log (z hH.eigenvalues r))
      (matEntropy (gibbs_pd B).isHermitian) r := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  have h := gibbs_attain B
  rw [scaled_exp_trace hH,gibbs_energy_formula hH r] at h
  have he : matEntropy (gibbs_pd B).isHermitian =
      Real.log (z hH.eigenvalues r) -
        (∑ i, Real.exp (hH.eigenvalues i/r) * (hH.eigenvalues i/r)) / z hH.eigenvalues r := by
    linarith
  change HasDerivAt _ (matEntropy (gibbs_pd B).isHermitian) r
  rw [he]
  exact logSoft_derivative _ hr

#print axioms entropy_derivative
end PlatypusThermalDerivative
