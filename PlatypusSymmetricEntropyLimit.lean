module
public import PlatypusSymmetricEntropyIntegral

@[expose] public section
namespace PlatypusSymmetricEntropyLimit
open Set MeasureTheory Matrix Filter Finset
open PlatypusFrenkelMidpoint PlatypusFrenkelEntropy PlatypusMidpointProfile
open PlatypusMidpointCorrectionBound PlatypusAffinityDeficiency PlatypusScalarAffinity
open PlatypusAffinityLimit PlatypusUniformGrid PlatypusNormalizedEntropyLimit
open PlatypusSymmetricEntropyIntegral
open scoped ComplexOrder Topology

theorem js_weight_bound {t : ℝ} (ht : 0 < t) :
    1/(2*t*(1+t)) ≤ t^(-(3/2):ℝ) := by
  have hs : Real.sqrt t ≤ 1+t := by
    nlinarith [Real.sq_sqrt ht.le,sq_nonneg (Real.sqrt t-1/2)]
  have hr : t^(-(3/2):ℝ)*(t*Real.sqrt t)=1 := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => rhs; lhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht,← Real.rpow_add ht]
    norm_num
  apply (div_le_iff₀ (by positivity)).2
  calc
    1 = t^(-(3/2):ℝ)*(t*Real.sqrt t) := hr.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (show t*Real.sqrt t ≤ 2*t*(1+t) by
        have hg := mul_le_mul_of_nonneg_left hs ht.le
        nlinarith [sq_nonneg t])
      (Real.rpow_nonneg ht.le _)

theorem js_dominated {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : 0 ≤ 1-f t ∧ 1-f t ≤ min t 1) : ‖jsKernel f t‖ ≤ kernel 1 1 t := by
  have h := correction_bounds hd
  rw [jsKernel, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h.1 (by positivity)),
      div_eq_mul_inv, ← one_div, kernel, mul_one, min_comm]
  exact mul_le_mul h.2 (js_weight_bound ht) (one_div_nonneg.mpr (by positivity))
    (le_min ht.le zero_le_one)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem simultaneous_js_affinity {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let hM := (midpoint_psd hA hB).isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) ∧
      Tendsto (fun m => ∫ t in Ioi 0,
        jsKernel (classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)) t)
        atTop (𝓝 ((entropyDifference A (midpoint A B) hA.isHermitian hM +
          entropyDifference B (midpoint A B) hB.isHermitian hM)/2)) := by
  dsimp only
  rw [midpoint_js_entropy hA hB ha hb]
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv,haff⟩ := matrix_affinity_limit hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,haff,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hmeas (m : ℕ) : Measurable (jsKernel (C m)) := by
    have h := classical_measurable (f (knot m (n m))) (P m) (Q m) (n m+1)
    change Measurable (C m) at h
    unfold jsKernel
    fun_prop
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖jsKernel (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun t ht => ?_)
    exact js_dominated ht (deficiency_bounds (P m) (Q m) _ _ (hA₀ m) (hn m) (hP m) (hQ m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => jsKernel (C m) t) atTop (𝓝 (jsKernel f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Eventually.of_forall (fun t ht => ?_)
    exact ((hconv t ht.le).sub_const (max (1-t) 0)).div_const (2*t*(1+t))
  exact tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (hmeas m).aestronglyMeasurable) hm hdom hpt

#print axioms simultaneous_js_affinity
end PlatypusSymmetricEntropyLimit
