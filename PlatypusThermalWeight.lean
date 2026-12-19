module
public import PlatypusThermalSite

@[expose] public section
namespace PlatypusThermalWeight
open Matrix PlatypusThermalDerivative PlatypusGibbsDensity PlatypusInertiaResolvent
open PlatypusTraceExpVariational PlatypusSurvivingBlocks PlatypusConcreteBudget
open PlatypusMatrixLogWeights
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

noncomputable def thermalWeight {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :=
  ((matExp (smul_hermitian hH (1/r))).trace.re)^r

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem thermalWeight_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    0 < thermalWeight hH r :=
  Real.rpow_pos_of_pos (z_positive _) _

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem thermalWeight_eq_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (r : ℝ) :
    thermalWeight hH r = Real.exp (r * Real.log (z hH.eigenvalues r)) := by
  unfold thermalWeight
  rw [scaled_exp_trace, Real.rpow_def_of_pos (z_pos _ _), mul_comm r]

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem thermalWeight_time_derivative {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {t : ℝ} (ht : t < 1) :
    let B := smul_hermitian hH (1/(1-t))
    HasDerivAt (fun t => thermalWeight hH (1-t))
      (-thermalWeight hH (1-t) * matEntropy (gibbs_pd B).isHermitian) t := by
  dsimp only
  let B := smul_hermitian hH (1/(1-t))
  have he := entropy_derivative hH (sub_pos.mpr ht)
  change HasDerivAt (fun r => r * Real.log (z hH.eigenvalues r))
    (matEntropy (gibbs_pd B).isHermitian) (1-t) at he
  have hc := he.exp.comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  have hf : (fun x => thermalWeight hH (1-x)) =
      (fun x => Real.exp (x * Real.log (z hH.eigenvalues x))) ∘ (fun x => 1-x) := by
    funext x
    exact thermalWeight_eq_exp hH _
  rw [hf]
  convert hc using 1
  rw [thermalWeight_eq_exp]
  ring

omit [Fintype κ] [DecidableEq κ] [Nonempty κ] in
theorem gibbs_normExp {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    gibbs hM = (Real.exp (-Real.log (matExp hM).trace.re) : ℂ) • matExp hM := by
  unfold gibbs
  exact exp_shift hM _ _

theorem gibbs_reindex {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (e : κ ≃ ι)
    (hB : (H.submatrix e e).IsHermitian) :
    gibbs hB = (gibbs hH).submatrix e e := by
  have he : matExp hB = (matExp hH).submatrix e e := spectral_reindex hH e hB _
  have ht : (matExp hB).trace.re = (matExp hH).trace.re := by rw [he, trace_reindex]
  rw [gibbs_normExp hB, gibbs_normExp hH, ht, he]
  rfl

omit [Nonempty ι] [Nonempty κ] in
theorem thermalWeight_reindex {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (e : κ ≃ ι)
    (hB : (H.submatrix e e).IsHermitian) (r : ℝ) :
    thermalWeight hB r = thermalWeight hH r := by
  unfold thermalWeight matExp
  have hS : (((1/r : ℝ) : ℂ) • H).submatrix e e = ((1/r : ℝ) : ℂ) • H.submatrix e e := rfl
  let hC : ((((1/r : ℝ) : ℂ) • H).submatrix e e).IsHermitian :=
    hS.symm ▸ smul_hermitian hB (1/r)
  change (spectralMatrix hC Real.exp).trace.re ^ r = _
  rw [spectral_reindex (smul_hermitian hH (1/r)) e hC, trace_reindex]

#print axioms thermalWeight_time_derivative
#print axioms gibbs_reindex
end PlatypusThermalWeight
