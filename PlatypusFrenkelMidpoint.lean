module
public import PlatypusFrenkelEntropy

@[expose] public section
namespace PlatypusFrenkelMidpoint
open Matrix MeasureTheory PlatypusMatrixLogWeights PlatypusFrenkelMeasurable PlatypusSpectralEffects
open PlatypusFrenkelMajorant PlatypusFrenkelEntropy PlatypusInertiaHermitian PlatypusInertiaResolvent
open scoped ComplexOrder BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def midpoint (A B : CMat ι) : CMat ι := ((1/2 : ℝ) : ℂ) • (A+B)

omit [Fintype ι] [DecidableEq ι] in
theorem midpoint_psd {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (midpoint A B).PosSemidef := by
  unfold midpoint
  exact (hA.add hB).smul (Complex.zero_le_real.mpr (by norm_num : 0 ≤ (1/2 : ℝ)))

omit [DecidableEq ι] in
theorem quad_midpoint (A B : CMat ι) (x : ι → ℂ) :
    (quad (midpoint A B) x).re = (1/2 : ℝ) * ((quad A x).re + (quad B x).re) := by
  unfold midpoint
  rw [quad_real_smul]
  simp only [quad_dot, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

theorem midpoint_kernel_weights {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (i : ι) (h : (midpoint_psd hA hB).isHermitian.eigenvalues i = 0) :
    spectralWeight A (midpoint_psd hA hB).isHermitian i = 0 ∧
    spectralWeight B (midpoint_psd hA hB).isHermitian i = 0 := by
  let H := (midpoint_psd hA hB).isHermitian
  let x := PlatypusUnitaryTesting.Col (H.eigenvectorUnitary : CMat ι) i
  have hM : (quad (midpoint A B) x).re = 0 := (spectralWeight_self_eq H i).trans h
  rw [quad_midpoint] at hM
  have ha := quad_nonneg_psd hA x
  have hb := quad_nonneg_psd hB x
  change (quad A x).re = 0 ∧ (quad B x).re = 0
  constructor <;> linarith

/-- A normalized or unnormalized midpoint uses its natural support, so
both relative-entropy integrals hold even with a common nullspace. -/
theorem frenkel_midpoint {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let M := midpoint A B
    let hM := (midpoint_psd hA hB).isHermitian
    Integrable (hockeyDifference A M hA.isHermitian hM) ∧
    Integrable (hockeyDifference B M hB.isHermitian hM) ∧
    (∫ t : ℝ, (hockeyDifference A M hA.isHermitian hM t +
      hockeyDifference B M hB.isHermitian hM t)/2) =
      (entropyDifference A M hA.isHermitian hM + entropyDifference B M hB.isHermitian hM)/2 := by
  dsimp only
  have ha := frenkel_unsplit_supported hA (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).1)
  have hb := frenkel_unsplit_supported hB (midpoint_psd hA hB)
    (fun i hi => (midpoint_kernel_weights hA hB i hi).2)
  refine ⟨ha.1, hb.1, ?_⟩
  rw [integral_div, integral_add ha.1 hb.1, ha.2, hb.2]

#print axioms midpoint_kernel_weights
#print axioms frenkel_midpoint
end PlatypusFrenkelMidpoint
