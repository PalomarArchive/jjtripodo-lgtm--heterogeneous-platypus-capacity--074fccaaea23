module
public import PlatypusClassicalPosteriorBound

@[expose] public section
namespace PlatypusTestingEntropyBound
open Set Filter MeasureTheory Matrix Finset
open PlatypusClassicalJS PlatypusClassicalPosteriorBound PlatypusEntropyShape
open PlatypusFrenkelMidpoint PlatypusFrenkelEntropy PlatypusMidpointProfile
open PlatypusSymmetricEntropyIntegral PlatypusSymmetricEntropyLimit PlatypusAffinityLimit PlatypusUniformGrid
open scoped ComplexOrder Topology

theorem padded_bound (a : ℝ) (P Q : ℕ → ℝ) (n : ℕ)
    (ha : 0 ≤ a) (h0 : ∀ i, 0 ≤ P i ∧ 0 ≤ Q i)
    (hP : a+(∑ i ∈ range n, P i)=1) (hQ : (∑ i ∈ range n, Q i)=1) :
    (∫ t in Ioi (0:ℝ), jsKernel (classicalCurve a P Q n) t) +
      cost ((∑ i ∈ range n, Real.sqrt (P i*Q i))/2) ≤ Real.log 2 := by
  let p : Option (Fin n) → ℝ := fun i => i.elim a (fun k => P k)
  let q : Option (Fin n) → ℝ := fun i => i.elim 0 (fun k => Q k)
  have hp (i) : 0 ≤ p i := by cases i <;> simp [p,ha,(h0 _).1]
  have hq (i) : 0 ≤ q i := by cases i <;> simp [q,(h0 _).2]
  have hp1 : ∑ i, p i = 1 := by
    rw [Fintype.sum_option]
    simpa only [p,Option.elim_none,Option.elim_some,Fin.sum_univ_eq_sum_range] using hP
  have hq1 : ∑ i, q i = 1 := by
    rw [Fintype.sum_option]
    simpa only [q,Option.elim_none,Option.elim_some,Fin.sum_univ_eq_sum_range,zero_add] using hQ
  have hc : cf p q = classicalCurve a P Q n := by
    funext t
    unfold cf classicalCurve
    rw [Fintype.sum_option]
    simp [p,q,ha,max_comm]
    exact Fin.sum_univ_eq_sum_range (fun i => max (P i-t*Q i) 0) n
  have hf : (∑ i, Real.sqrt (p i*q i)) = ∑ i ∈ range n, Real.sqrt (P i*Q i) := by
    rw [Fintype.sum_option]
    simp [p,q]
    exact Fin.sum_univ_eq_sum_range (fun i => Real.sqrt (P i*Q i)) n
  simpa only [hc,hf] using classical_js_affinity_bound hp hq hp1 hq1

theorem cost_continuous : Continuous cost := by
  unfold cost rad
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact quantum entropy bound in terms of the overlap of the testing profile.
The log-Euclidean overlap estimate is not part of this theorem. -/
theorem matrix_js_testing_bound {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let hM := (midpoint_psd hA hB).isHermitian
    (entropyDifference A (midpoint A B) hA.isHermitian hM +
      entropyDifference B (midpoint A B) hB.isHermitian hM)/2 +
      cost ((∫ t in Ioi 0, densityKernel f t)/4/2) ≤ Real.log 2 := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let n := fun m : ℕ => (m+1)*(m+1)
  obtain ⟨P,Q,h0,hP,hQ,ha₀,hAff,hJS⟩ := simultaneous_js_affinity hA hB ha hb
  have hCost := cost_continuous.continuousAt.tendsto.comp (hAff.div_const 2)
  exact le_of_tendsto (hJS.add hCost) (Eventually.of_forall (fun m =>
    padded_bound (f (knot m (n m))) (P m) (Q m) (n m+1) (ha₀ m) (h0 m) (hP m) (hQ m)))

#print axioms matrix_js_testing_bound
end PlatypusTestingEntropyBound
