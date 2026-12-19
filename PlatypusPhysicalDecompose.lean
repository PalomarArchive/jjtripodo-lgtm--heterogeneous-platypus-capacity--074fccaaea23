module
public import PlatypusSectorEnsemble
public import PlatypusSectorCoefficients
public import PlatypusPhysicalDensity

@[expose] public section
namespace PlatypusPhysicalDecompose
set_option maxHeartbeats 2000000
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusPhysicalDensity
open PlatypusSectorAverage PlatypusSectorCoefficients PlatypusSectorEnsemble
open PlatypusConcreteBudget PlatypusMarkedSums
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def compression (ρ : Matrix (ι → A) (ι → A) ℂ) (S : Finset ι) :
    Matrix (Spin S) (Spin S) ℂ := ρ.submatrix (inWord S) (inWord S)

def sectorMass (ρ : Matrix (ι → A) (ι → A) ℂ) (S : Finset ι) : ℝ :=
    (compression ρ S).trace.re

omit [Fintype ι] in
theorem inputBlock_word (S : Finset ι) (x : Spin S) (k : ι) :
    inputBlock (inWord S x k) = decide (k ∉ S) := by
  unfold inWord inputBlock
  by_cases h : k ∈ S
  · cases he : x ⟨k,h⟩ <;> simp [h,he]
  · simp [h]

theorem inputPinch_expand (ρ : Matrix (ι → A) (ι → A) ℂ)
    (S T : Finset ι) (x : Spin S) (y : Spin T) :
    inputPinch ρ (inWord S x) (inWord T y) = if S=T then ρ (inWord S x) (inWord T y) else 0 := by
  have h : (fun k => inputBlock (inWord S x k)) =
      (fun k => inputBlock (inWord T y k)) ↔ S=T := by
    simp only [inputBlock_word, funext_iff, decide_eq_decide]
    simpa only [not_iff_not] using (Finset.ext_iff : S=T ↔ ∀ k, k ∈ S ↔ k ∈ T).symm
  simp [inputPinch,h]

theorem sum_inputs (f : (ι → A) → ℂ) :
    (∑ x, f x) = ∑ S : Finset ι, ∑ x : Spin S, f (inWord S x) :=
  ((inputEquiv (ι := ι)).bijective.sum_comp f).symm.trans
    (Fintype.sum_sigma' (fun S (x : Spin S) => f (inWord S x)))

theorem collapse_inputs (ρ : Matrix (ι → A) (ι → A) ℂ)
    (C : (ι → A) → (ι → A) → ℂ) :
    (∑ x : ι → A, ∑ y : ι → A, C x y * inputPinch ρ x y) =
      ∑ S : Finset ι, ∑ x : Spin S, ∑ y : Spin S,
        C (inWord S x) (inWord S y) * compression ρ S x y := by
  rw [sum_inputs]
  apply Finset.sum_congr rfl
  intro S _
  apply Finset.sum_congr rfl
  intro x _
  rw [sum_inputs]
  simp only [inputPinch_expand]
  rw [Finset.sum_eq_single S]
  · simp [compression]
  · intro T _ ht
    simp [ht.symm]
  · simp

theorem sectorMass_sum (ρ : Matrix (ι → A) (ι → A) ℂ) :
    ∑ S, sectorMass ρ S = ρ.trace.re := by
  have h := (sum_inputs (fun x => ρ x x)).symm
  simpa only [sectorMass, compression, Matrix.trace, Matrix.diag, submatrix_apply, Complex.re_sum]
    using congrArg Complex.re h

theorem liftDensity_entry (S : Finset ι) (ω : Matrix (Spin S) (Spin S) ℂ)
    (e e' : Spin (Finset.univ : Finset ι)) :
      liftDensity (Finset.subset_univ S) ω e e' =
        if restriction (S := (Finset.univ : Finset ι) \ S) e =
            restriction (S := (Finset.univ : Finset ι) \ S) e'
        then (1/2:ℂ)^miss S * ω (restriction (S := S) e) (restriction (S := S) e') else 0 := by
  unfold liftDensity
  simp only [submatrix_apply,blockDiagonal_apply,bit_weight,Matrix.smul_apply,smul_eq_mul]
  rfl

theorem environment_decompose (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.submatrix (environment ca ρ : Matrix (ι → E) (ι → E) ℂ) environmentEquiv environmentEquiv =
      ∑ S : Finset ι, liftDensity (Finset.subset_univ S) (compression ρ S) := by
  ext e e'
  change environment ca ρ (environmentEquiv e) (environmentEquiv e') = _
  rw [← environment_inputPinch ca ρ]
  unfold environment
  rw [collapse_inputs]
  simp only [Matrix.sum_apply,liftDensity_entry]
  apply Finset.sum_congr rfl
  intro S _
  simp_rw [env_same_prod]
  by_cases h : restriction (S := (Finset.univ : Finset ι) \ S) e =
      restriction (S := (Finset.univ : Finset ι) \ S) e'
  · simp only [h,true_and,ite_true,ite_mul,zero_mul]
    rw [Finset.sum_eq_single (restriction (S := S) e)]
    · simp [eq_comm]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · simp [h]

#print axioms environment_decompose
end PlatypusPhysicalDecompose
