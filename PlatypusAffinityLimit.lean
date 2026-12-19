module
public import PlatypusScalarAffinity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace PlatypusAffinityLimit
open MeasureTheory Set Filter Finset
open PlatypusScalarAffinity PlatypusAffinityDeficiency PlatypusUniformGrid PlatypusMidpointProfile
open scoped Topology ComplexOrder

noncomputable def densityKernel (f : ℝ → ℝ) (t : ℝ) : ℝ := (1-f t)*t^(-(3/2):ℝ)

noncomputable def classicalCurve (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a + ∑ i ∈ range n, max (P i-t*Q i) 0

theorem classical_kernel (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (t : ℝ) :
    densityKernel (classicalCurve a P Q n) t = ∑ i ∈ range n, kernel (P i) (Q i) t := by
  rw [densityKernel,classicalCurve,deficiency_eq_sum_min P Q a n hP t,sum_mul]
  rfl

theorem classical_integral (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (hP : a+(∑ i ∈ range n, P i)=1) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i) :
    IntegrableOn (densityKernel (classicalCurve a P Q n)) (Ioi 0) ∧
    (∫ t in Ioi 0, densityKernel (classicalCurve a P Q n) t) =
      4*(∑ i ∈ range n, Real.sqrt (P i*Q i)) := by
  have h := fun i => scalar_affinity (hn i).1 (hn i).2
  have hI : ∀ i ∈ range n, Integrable (kernel (P i) (Q i)) (volume.restrict (Ioi 0)) :=
    fun i _ => (h i).1
  have he := funext (classical_kernel a P Q n hP)
  rw [he]
  refine ⟨integrable_finsetSum _ hI,?_⟩
  rw [integral_finsetSum _ hI,mul_sum]
  exact sum_congr rfl (fun i _ => (h i).2)

theorem classical_dominated (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (ha : 0 ≤ a) (hP : a+(∑ i ∈ range n, P i)=1)
    (hQ : (∑ i ∈ range n, Q i)=1) (hn : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖densityKernel (classicalCurve a P Q n) t‖ ≤ kernel 1 1 t := by
  have h := deficiency_bounds P Q a n ha hn hP hQ ht
  change 0 ≤ 1-classicalCurve a P Q n t ∧ 1-classicalCurve a P Q n t ≤ min t 1 at h
  have hp := Real.rpow_nonneg ht (-(3/2):ℝ)
  rw [Real.norm_eq_abs,densityKernel,abs_of_nonneg (mul_nonneg h.1 hp),kernel,mul_one,min_comm]
  exact mul_le_mul_of_nonneg_right h.2 hp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Along a single sequence of finite classical pairs, the classical
Hellinger affinity tends to one quarter of the actual matrix testing integral. -/
theorem matrix_affinity_limit {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      (∀ t ≥ 0, Tendsto (fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1) t)
        atTop (𝓝 (f t))) ∧
      Tendsto (fun m => ∑ i ∈ range (n m+1), Real.sqrt (P m i*Q m i))
        atTop (𝓝 ((∫ t in Ioi 0, densityKernel f t)/4)) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,hn,hP,hQ,hA₀,hconv⟩ := uniform_grid_converges hA hB ha hb
  refine ⟨P,Q,hn,hP,hQ,hA₀,hconv,?_⟩
  let C := fun m => classicalCurve (f (knot m (n m))) (P m) (Q m) (n m+1)
  have hc := fun m => classical_integral (f (knot m (n m))) (P m) (Q m) (n m+1) (hP m) (hn m)
  have hm := (scalar_affinity (P := 1) (Q := 1) zero_le_one zero_le_one).1
  have hdom : ∀ m, ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), ‖densityKernel (C m) t‖ ≤ kernel 1 1 t := by
    intro m
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact Filter.Eventually.of_forall (fun t ht => classical_dominated _ _ _ _ (hA₀ m) (hP m) (hQ m) (hn m) ht.le)
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))),
      Tendsto (fun m => densityKernel (C m) t) atTop (𝓝 (densityKernel f t)) := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    exact ((tendsto_const_nhds.sub (hconv t ht.le)).mul_const (t^(-(3/2):ℝ)))
  have hv := tendsto_integral_of_dominated_convergence (kernel 1 1)
    (fun m => (hc m).1.aestronglyMeasurable) hm hdom hpt
  have he := hv.div_const 4
  apply he.congr'
  exact Filter.Eventually.of_forall (fun m => by dsimp only; rw [(hc m).2]; ring)

#print axioms classical_integral
#print axioms matrix_affinity_limit
end PlatypusAffinityLimit
