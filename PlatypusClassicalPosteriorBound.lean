module
public import PlatypusClassicalJS

@[expose] public section
namespace PlatypusClassicalPosteriorBound
open Finset Set MeasureTheory
open PlatypusClassicalJS PlatypusEntropyShape PlatypusEntropyJensen
open PlatypusSymmetricEntropyIntegral

theorem log_atom_side {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p*(Real.log p - Real.log ((p+q)/2)) =
    p*(Real.log (p/(p+q)) + Real.log 2) := by
  by_cases hz : p = 0
  · simp [hz]
  have hs : p+q ≠ 0 := by linarith [lt_of_le_of_ne hp (Ne.symm hz)]
  rw [Real.log_div hz hs, Real.log_div hs (by norm_num : (2:ℝ) ≠ 0)]
  ring

theorem atom_posterior {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    atom p q = (p+q)/2 * (Real.log 2 - Real.binEntropy (p/(p+q))) := by
  by_cases hz : p+q = 0
  · have hp' : p=0 := by linarith
    have hq' : q=0 := by linarith
    simp [atom,hp',hq']
  have h1 : 1-p/(p+q) = q/(p+q) := by field_simp [hz]; ring
  unfold atom
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    log_atom_side hp hq, (by simpa only [add_comm q p] using log_atom_side hq hp : q*(Real.log q - Real.log ((p+q)/2)) = q*(Real.log (q/(p+q)) + Real.log 2)), h1]
  unfold Real.negMulLog
  calc
    _ = (p+q)/2*Real.log 2 + (p*Real.log (p/(p+q)) + q*Real.log (q/(p+q)))/2 := by ring
    _ = _ := by field_simp [hz]; ring

theorem weighted_overlap {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (p+q)/2 * posteriorOverlap (p/(p+q)) = Real.sqrt (p*q)/2 := by
  unfold posteriorOverlap
  by_cases hz : p+q = 0
  · have hp' : p=0 := by linarith
    have hq' : q=0 := by linarith
    simp [hp',hq']
  have hs : 0 < p+q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm hz)
  have h1 : 1-p/(p+q) = q/(p+q) := by field_simp [hz]; ring
  rw [h1,div_mul_div_comm,← pow_two,Real.sqrt_div (mul_nonneg hp hq),
    Real.sqrt_sq hs.le]
  field_simp [hz]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem classical_js_affinity_bound {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1) :
    (∫ t in Ioi (0:ℝ), jsKernel (cf p q) t) +
      cost ((∑ i, Real.sqrt (p i*q i))/2) ≤ Real.log 2 := by
  let w := fun i => (p i+q i)/2
  let x := fun i => p i/(p i+q i)
  have hw0 (i : ι) : 0 ≤ w i := div_nonneg (add_nonneg (hp i) (hq i)) (by norm_num)
  have hw1 : ∑ i, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div,Finset.sum_add_distrib,hP,hQ]; norm_num
  have hx (i : ι) : x i ∈ Icc (0:ℝ) 1 := by
    dsimp [x]
    have hs := add_nonneg (hp i) (hq i)
    refine ⟨div_nonneg (hp i) hs, ?_⟩
    by_cases hh : p i+q i=0
    · simp [hh]
    · exact (div_le_one (lt_of_le_of_ne hs (Ne.symm hh))).2 (by linarith [hq i])
  have hb := posterior_finset_jensen Finset.univ w x (fun i _ => hw0 i) hw1 (fun i _ => hx i)
  have hsum : (∑ i, w i*posteriorOverlap (x i)) = (∑ i, Real.sqrt (p i*q i))/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => weighted_overlap (hp i) (hq i))
  have hat : (∑ i, atom (p i) (q i)) =
      Real.log 2-(∑ i, w i*Real.binEntropy (x i)) := by
    simp only [fun i => atom_posterior (hp i) (hq i), ← show ∀ i, w i = (p i+q i)/2 from fun _ => rfl]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,hw1,one_mul]
    rfl
  rw [hsum] at hb
  rw [classical_integral hp hq hP hQ,hat]
  linarith

#print axioms classical_js_affinity_bound
end PlatypusClassicalPosteriorBound
