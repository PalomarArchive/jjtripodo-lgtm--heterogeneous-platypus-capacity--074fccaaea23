module
public import PlatypusUnitaryTesting
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section
namespace PlatypusHermitianTesting
open Matrix PlatypusSpectralEffects
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem hermitian_pencil {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ((t : ℂ) • A - B).IsHermitian :=
  (hA.smul (show IsSelfAdjoint (t : ℂ) from by
    change star (t : ℂ) = (t : ℂ)
    simp)).sub hB

noncomputable def curve {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ :=
  PlatypusTestingCurve.posTrace (hermitian_pencil hA hB t).eigenvalues

theorem curve_isGreatest {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val) (curve hA hB) := by
  let H := hermitian_pencil hA hB
  apply PlatypusUnitaryTesting.curve_of_diagonalization A B
    (fun t => (H t).eigenvectorUnitary) (fun t => (H t).eigenvalues)
  · intro t
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self (H t).eigenvectorUnitary
  · intro t
    simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self (H t).eigenvectorUnitary
  · intro t
    simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose, Function.comp_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      (H t).spectral_theorem

#print axioms curve_isGreatest
end PlatypusHermitianTesting
