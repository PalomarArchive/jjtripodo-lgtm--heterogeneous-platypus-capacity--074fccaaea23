module

public import PhysicalBiasedChannel

@[expose] public section

namespace HeterogeneousPlatypus
open Finset PlatypusChannel
set_option maxHeartbeats 1000000

/-- Computational two-dimensional encoder for the favorable platypus branch. -/
def goodInput : Bool → A := fun x => if x then 1 else 0

/-- Valid marked pair for the classical complementary channel. -/
def goodSupport (x z : Bool) : Prop := x = false ∨ z = false

instance goodSupportDecidable (x z : Bool) : Decidable (goodSupport x z) :=
  inferInstanceAs (Decidable (x = false ∨ z = false))

/-- The receiver basis label jointly determines the input symbol and
environment symbol on the supported pairs. -/
def goodReceiver (x z : Bool) : B := if x then 2 else if z then 1 else 0

def goodEnv (z : Bool) : E := if z then 1 else 0

noncomputable def goodWeight (p : ℝ) (x z : Bool) : ℝ :=
  if x then (if z then 0 else 1) else (if z then 1-p else p)

theorem goodReceiver_injective :
    Function.Injective (fun a : {a : Bool × Bool // goodSupport a.1 a.2} =>
      goodReceiver a.1.1 a.1.2) := by
  rintro ⟨⟨x,z⟩,hx⟩ ⟨⟨y,w⟩,hy⟩ h
  change x = false ∨ z = false at hx
  change y = false ∨ w = false at hy
  change goodReceiver x z = goodReceiver y w at h
  cases x <;> cases z <;> cases y <;> cases w <;>
    simp_all [goodReceiver,goodSupport]
  all_goals first | exact hy.elim (by decide) (by decide) | exact hx.elim (by decide) (by decide)

theorem goodWeight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x z : Bool) :
    0 ≤ goodWeight p x z := by
  cases x <;> cases z <;> simp [goodWeight,hp0,sub_nonneg.mpr hp1]

theorem goodWeight_normalizes (p : ℝ) (x : Bool) : ∑ z : Bool, goodWeight p x z = 1 := by
  cases x <;> simp [goodWeight]

theorem goodWeight_zero_offSupport (p : ℝ) (x z : Bool) (h : ¬ goodSupport x z) :
    goodWeight p x z = 0 := by
  cases x <;> cases z <;> simp_all [goodSupport,goodWeight]

theorem goodInput_stinespring_entry (p : ℝ) (b : B) (x z : Bool) :
    ampHet p b (goodEnv z) (goodInput x) =
      if b = goodReceiver x z then (Real.sqrt (goodWeight p x z) : ℂ) else 0 := by
  fin_cases b <;> cases x <;> cases z <;>
    norm_num [ampHet,goodEnv,goodInput,goodReceiver,goodWeight]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem goodReceiver_product_injective :
    Function.Injective (fun a : {a : (ι → Bool) × (ι → Bool) //
      ∀ i, goodSupport (a.1 i) (a.2 i)} =>
      fun i => goodReceiver (a.1.1 i) (a.1.2 i)) := by
  rintro ⟨⟨x,z⟩,hx⟩ ⟨⟨y,w⟩,hy⟩ h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    have e := goodReceiver_injective (a₁ := ⟨(x i,z i),hx i⟩)
      (a₂ := ⟨(y i,w i),hy i⟩) (congrFun h i)
    exact congrArg (fun a : {a : Bool × Bool // goodSupport a.1 a.2} => a.1.1) e
  · funext i
    have e := goodReceiver_injective (a₁ := ⟨(x i,z i),hx i⟩)
      (a₂ := ⟨(y i,w i),hy i⟩) (congrFun h i)
    exact congrArg (fun a : {a : Bool × Bool // goodSupport a.1 a.2} => a.1.2) e

omit [DecidableEq ι] in
theorem goodInput_tensor_entry (p : ι → ℝ) (b : ι → B) (x z : ι → Bool) :
    tensorAmpHet p b (fun i => goodEnv (z i)) (fun i => goodInput (x i)) =
      if b = (fun i => goodReceiver (x i) (z i)) then
        (∏ i, (Real.sqrt (goodWeight (p i) (x i) (z i)) : ℂ)) else 0 := by
  unfold tensorAmpHet
  simp only [goodInput_stinespring_entry]
  split
  · rename_i h
    subst b
    simp
  · rename_i h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

#print axioms goodReceiver_injective
#print axioms goodInput_stinespring_entry
#print axioms goodReceiver_product_injective
#print axioms goodInput_tensor_entry
end HeterogeneousPlatypus