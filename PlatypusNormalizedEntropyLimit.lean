module
public import PlatypusMidpointCorrectionBound

@[expose] public section
namespace PlatypusNormalizedEntropyLimit
open MeasureTheory Set Filter Finset
open PlatypusScalarAffinity PlatypusMidpointCorrectionBound PlatypusAffinityDeficiency
open PlatypusAffinityLimit PlatypusUniformGrid PlatypusMidpointProfile
open scoped Topology ComplexOrder

noncomputable def corrected (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (f t-max (1-t) 0)/(t*(1+t)^2)

theorem corrected_dominated {t v : ℝ} (ht : 0 < t)
    (hd : 0 ≤ 1-v ∧ 1-v ≤ min t 1) :
    ‖(v-max (1-t) 0)/(t*(1+t)^2)‖ ≤ kernel 1 1 t := by
  have h := correction_bounds hd
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
    div_eq_mul_inv,← one_div, kernel,mul_one,min_comm]
  exact mul_le_mul h.2 (normalized_midpoint_weight_le_affinity_weight ht)
    (one_div_nonneg.mpr (by positivity)) (le_min ht.le zero_le_one)

theorem classical_measurable (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ) :
    Measurable (classicalCurve a P Q n) := by
  unfold classicalCurve
  fun_prop

theorem corrected_measurable {f : ℝ → ℝ} (h : Measurable f) : Measurable (corrected f) := by
  unfold corrected
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Corrected normalized entropy integrals converge on the *same* sequence
whose classical affinities converge. This is a statement about the rational
weight; the conversion from midpoint relative entropy is a separate step. -/
theorem simultaneous_limits {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) ∧
      Tendsto (fun m => ∫ t in Ioi 0,
        corrected (classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)) t)
        atTop (𝓝 (∫ t in Ioi 0, corrected f t)) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv,haff⟩ := matrix_affinity_limit hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,haff,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖corrected (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact corrected_dominated ht (deficiency_bounds (P m) (Q m) _ _ (hA₀ m) (hn m) (hP m) (hQ m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => corrected (C m) t) atTop (𝓝 (corrected f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact ((hconv t ht.le).sub_const (max (1-t) 0)).div_const (t*(1+t)^2)
  exact tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (corrected_measurable (classical_measurable _ _ _ _)).aestronglyMeasurable) hm hdom hpt

#print axioms simultaneous_limits
end PlatypusNormalizedEntropyLimit
