module
public import PlatypusOverlapBridge

@[expose] public section
namespace PlatypusOverlapDefect
open Set Filter MeasureTheory Matrix
open PlatypusGeneralHockey PlatypusHockeyTriangle PlatypusOverlapBridge PlatypusAffinityLimit
open PlatypusMidpointProfile PlatypusMatrixLogWeights
open scoped ComplexOrder

theorem square_weight {s : ℝ} (hs : 0 < s) (v : ℝ) :
    2*s*(v*(s^2)^(-(3/2):ℝ)) = 2*(v/s^2) := by
  have he : (s^2)^(-(3/2):ℝ) = (s^3)⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs.le]
    norm_num
  rw [he]
  field_simp [hs.ne']

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Integrated cancellation bound with an arbitrary positive intermediate.
It permits an unnormalized intermediate and does not require the two
normalized states or the intermediate to commute. -/
theorem testing_defect_le_entropies {A T B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hT : T.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1)
    (hzA : ∀ i, hA.isHermitian.eigenvalues i = 0 → spectralWeight T hA.isHermitian i = 0)
    (hzB : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight T hB.isHermitian i = 0) :
    1-(∫ t in Ioi (0:ℝ), densityKernel (profile hA.isHermitian hB.isHermitian) t)/4 ≤
      (relEntropy hT.isHermitian hA.isHermitian + relEntropy hT.isHermitian hB.isHermitian)/2 := by
  let g := fun t => hockeyC hA.isHermitian hB.isHermitian t*t^(-(3/2):ℝ)
  let a := fun s => hockeyC hA.isHermitian hT.isHermitian s/s^2
  let b := fun s => hockeyC hT.isHermitian hB.isHermitian s/s
  have hD := testing_defect_identity hA hB ha hb
  change IntegrableOn g (Ioi 0) ∧ (∫ t in Ioi 0, g t) = _ at hD
  have ha' := hockeyC_backward hA hT hzA
  have hb' := hockeyC_forward hT hB hzB
  have hI₀ := (square_jacobian g).mp hD.1
  have hI₁ : IntegrableOn (fun s => 2*(a s+b s)) (Ioi (0:ℝ)) := by
    exact (ha'.1.add hb'.1).const_mul _
  have hpt : ∀ᵐ s ∂(volume.restrict (Ioi (0:ℝ))), 2*s*g (s^2) ≤ 2*(a s+b s) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun s hS => ?_)
    have hS' : 0 < s := hS
    dsimp only [g,a,b]
    rw [square_weight hS']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := div_le_div_of_nonneg_right
      (hockeyC_triangle hA.isHermitian hT.isHermitian hB.isHermitian hS') (by positivity : 0 ≤ s^2)
    rwa [add_div,show ∀ x : ℝ, s*x/s^2 = x/s from fun x => by field_simp [hS'.ne']] at h
  have hi := integral_mono_ae hI₀ hI₁ hpt
  have hrs : (∫ s in Ioi (0:ℝ), 2*(a s+b s)) =
      2*(relEntropy hT.isHermitian hA.isHermitian+relEntropy hT.isHermitian hB.isHermitian) := by
    rw [integral_const_mul, integral_add ha'.1 hb'.1,ha'.2,hb'.2]
  rw [← square_substitution g, hD.2,hrs] at hi
  linarith

#print axioms testing_defect_le_entropies
end PlatypusOverlapDefect
