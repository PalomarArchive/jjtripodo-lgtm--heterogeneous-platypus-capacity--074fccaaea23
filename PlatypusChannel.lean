module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.LinearCombination

/-! Exact coordinate reduction for the isometry in the Zoo statement.
The two partial traces are checked entrywise and for every finite tensor power.
These are linear-algebra claims, not entropy monotonicity or capacity claims. -/

@[expose] public section
namespace PlatypusChannel

open scoped BigOperators
abbrev A := Fin 3
abbrev B := Fin 3
abbrev E := Fin 2

variable {R : Type*} [CommRing R]

/-- Entries of the Stinespring matrix with real amplitudes, in a ring
which contains those amplitudes. Any other coefficient is zero. -/
def amp (a : R) (b : B) (e : E) (i : A) : R :=
  if i = 0 then
    if (b = 0 ∧ e = 0) ∨ (b = 1 ∧ e = 1) then a else 0
  else if b = 2 ∧ ((i = 1 ∧ e = 0) ∨ (i = 2 ∧ e = 1)) then 1 else 0

def receiverCoeff (a : R) (b b' : B) (i j : A) : R :=
  ∑ e : E, amp a b e i * amp a b' e j

def environmentCoeff (a : R) (e e' : E) (i j : A) : R :=
  ∑ b : B, amp a b e i * amp a b e' j

def inputBlock (i : A) : Bool := decide (i = 0)
def outputBlock (b : B) : Bool := decide (b ≠ 2)

theorem orthogonal_columns (a : R) (ha : 2 * a ^ 2 = 1) (i j : A) :
    ∑ b : B, ∑ e : E, amp a b e i * amp a b e j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [amp, Fin.sum_univ_succ]
  linear_combination ha

noncomputable def symmetricAmplitude : ℝ := Real.sqrt 2 / 2

theorem symmetricAmplitude_sq : 2 * symmetricAmplitude ^ 2 = 1 := by
  unfold symmetricAmplitude
  linear_combination (1 / 2 : ℝ) * (Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)))

theorem symmetric_isometry (i j : A) :
    ∑ b : B, ∑ e : E, amp symmetricAmplitude b e i * amp symmetricAmplitude b e j =
      if i = j then (1 : ℝ) else 0 :=
  orthogonal_columns symmetricAmplitude symmetricAmplitude_sq i j

/-- The complementary output kills coherences between zero and the other inputs. -/
theorem environmentCoeff_cross (a : R) (e e' : E) (i j : A)
    (h : inputBlock i ≠ inputBlock j) : environmentCoeff a e e' i j = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases e <;> fin_cases e' <;>
    simp_all [inputBlock, environmentCoeff, amp]

/-- The receiver block of any nonzero amplitude equals its input block. -/
theorem amp_eq_zero_of_blocks (a : R) (b : B) (e : E) (i : A)
    (h : outputBlock b ≠ inputBlock i) : amp a b e i = 0 := by
  fin_cases i <;> fin_cases b <;> fin_cases e <;> simp_all [amp, inputBlock, outputBlock]

section Tensor

variable {S : Type*} [Fintype S] [DecidableEq S]

def inputPinch (ρ : (S → A) → (S → A) → R) (i j : S → A) : R :=
  if (fun k => inputBlock (i k)) = (fun k => inputBlock (j k)) then ρ i j else 0

def outputPinch (ρ : (S → B) → (S → B) → R) (b b' : S → B) : R :=
  if (fun k => outputBlock (b k)) = (fun k => outputBlock (b' k)) then ρ b b' else 0

/-- Complementary channel on words of arbitrary finite length. -/
def environment (a : R) (ρ : (S → A) → (S → A) → R) (e e' : S → E) : R :=
  ∑ i : S → A, ∑ j : S → A,
    (∏ k : S, environmentCoeff a (e k) (e' k) (i k) (j k)) * ρ i j

/-- Receiver channel on words of arbitrary finite length. -/
def receiver (a : R) (ρ : (S → A) → (S → A) → R) (b b' : S → B) : R :=
  ∑ i : S → A, ∑ j : S → A,
    (∏ k : S, receiverCoeff a (b k) (b' k) (i k) (j k)) * ρ i j

/-- Coefficients of the tensor-power Stinespring matrix. -/
def tensorAmp (a : R) (b : S → B) (e : S → E) (i : S → A) : R :=
  ∏ k : S, amp a (b k) (e k) (i k)

/-- The full output matrix, sandwiched by the dilation and its transpose.
At the displayed real amplitudes the transpose is the adjoint. -/
def dilated (a : R) (ρ : (S → A) → (S → A) → R)
    (b b' : S → B) (e e' : S → E) : R :=
  ∑ i : S → A, ∑ j : S → A, (tensorAmp a b e i * tensorAmp a b' e' j) * ρ i j

theorem environment_is_partial_trace (a : R) (ρ : (S → A) → (S → A) → R)
    (e e' : S → E) :
    (∑ b : S → B, dilated a ρ b b e e') = environment a ρ e e' := by
  unfold dilated environment environmentCoeff tensorAmp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

theorem receiver_is_partial_trace (a : R) (ρ : (S → A) → (S → A) → R)
    (b b' : S → B) :
    (∑ e : S → E, dilated a ρ b b' e e) = receiver a ρ b b' := by
  unfold dilated receiver receiverCoeff tensorAmp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

omit [DecidableEq S] in
private theorem get_disagreement {T : Type*} {f g : S → T} (h : f ≠ g) :
    ∃ k : S, f k ≠ g k := by
  classical
  by_contra! h'
  exact h (funext h')

theorem environment_inputPinch (a : R) (ρ : (S → A) → (S → A) → R) :
    environment a (inputPinch ρ) = environment a ρ := by
  funext e e'
  unfold environment
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
  · simp [inputPinch, h]
  · obtain ⟨k, hk⟩ := get_disagreement h
    have hz : (∏ k : S, environmentCoeff a (e k) (e' k) (i k) (j k)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (environmentCoeff_cross a _ _ _ _ hk)
    simp [hz]

private theorem receiverCoeff_zero_left (a : R) (b b' : B) (i j : A)
    (h : outputBlock b ≠ inputBlock i) : receiverCoeff a b b' i j = 0 := by
  simp [receiverCoeff, amp_eq_zero_of_blocks a b _ i h]

private theorem receiverCoeff_zero_right (a : R) (b b' : B) (i j : A)
    (h : outputBlock b' ≠ inputBlock j) : receiverCoeff a b b' i j = 0 := by
  simp [receiverCoeff, amp_eq_zero_of_blocks a b' _ j h]

theorem receiver_inputPinch (a : R) (ρ : (S → A) → (S → A) → R) :
    receiver a (inputPinch ρ) = outputPinch (receiver a ρ) := by
  funext b b'
  by_cases h : (fun k => outputBlock (b k)) = (fun k => outputBlock (b' k))
  · simp only [outputPinch, ite_eq_left h, receiver]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases g : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
    · simp [inputPinch, g]
    · obtain ⟨k, hk⟩ := get_disagreement g
      have hb := congrFun h k
      have hz : receiverCoeff a (b k) (b' k) (i k) (j k) = 0 := by
        by_cases H : outputBlock (b k) = inputBlock (i k)
        · apply receiverCoeff_zero_right
          intro H'
          exact hk (H.symm.trans (hb.trans H'))
        · exact receiverCoeff_zero_left a _ _ _ _ H
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul, zero_mul]
  · simp only [outputPinch, ite_eq_right h, receiver]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases g : (fun k => inputBlock (i k)) = (fun k => inputBlock (j k))
    · obtain ⟨k, hk⟩ := get_disagreement h
      have hi := congrFun g k
      have hz : receiverCoeff a (b k) (b' k) (i k) (j k) = 0 := by
        by_cases H : outputBlock (b k) = inputBlock (i k)
        · apply receiverCoeff_zero_right
          intro H'
          exact hk (H.trans (hi.trans H'.symm))
        · exact receiverCoeff_zero_left a _ _ _ _ H
      rw [Finset.prod_eq_zero (Finset.mem_univ k) hz, zero_mul]
    · simp [inputPinch, g]

end Tensor
#print axioms symmetric_isometry
#print axioms environment_is_partial_trace
#print axioms receiver_is_partial_trace
#print axioms environment_inputPinch
#print axioms receiver_inputPinch

end PlatypusChannel
