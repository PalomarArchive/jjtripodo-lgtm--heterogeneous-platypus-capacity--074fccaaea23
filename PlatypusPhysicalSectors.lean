module
public import PlatypusSectorAverage
public import PlatypusChannel

@[expose] public section
namespace PlatypusPhysicalSectors
open Matrix Finset PlatypusChannel PlatypusSectorAverage
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def inSector (x : ι → A) : Finset ι := Finset.univ.filter (fun i => x i ≠ 0)
def outSector (x : ι → B) : Finset ι := Finset.univ.filter (fun i => x i = 2)

def inWord (S : Finset ι) (f : Spin S) : ι → A :=
  fun i => if hi : i ∈ S then if f ⟨i,hi⟩ then 2 else 1 else 0

def outWord (S : Finset ι) (f : Spin (Finset.univ \ S)) : ι → B :=
  fun i => if hi : i ∈ S then 2
    else if f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩ then 1 else 0

def inBits (x : ι → A) : Spin (inSector x) := fun i => decide (x i.1 = 2)
def outBits (x : ι → B) : Spin (Finset.univ \ outSector x) := fun i => decide (x i.1 = 1)

theorem inSector_word (S : Finset ι) (f : Spin S) : inSector (inWord S f) = S := by
  apply Finset.ext
  intro i
  have hm : i ∈ inSector (inWord S f) ↔ inWord S f i ≠ 0 := by simp [inSector]
  rw [hm]
  unfold inWord
  by_cases hi : i ∈ S
  · rw [dite_eq_left hi]
    cases (f ⟨i,hi⟩) <;> norm_num [hi]
  · simp [hi]

theorem outSector_word (S : Finset ι) (f : Spin (Finset.univ \ S)) :
    outSector (outWord S f) = S := by
  apply Finset.ext
  intro i
  have hm : i ∈ outSector (outWord S f) ↔ outWord S f i = 2 := by simp [outSector]
  rw [hm]
  unfold outWord
  by_cases hi : i ∈ S
  · simp [hi]
  · rw [dite_eq_right hi]
    cases (f ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩⟩) <;> norm_num [hi]

theorem inWord_bits (x : ι → A) : inWord (inSector x) (inBits x) = x := by
  funext i
  unfold inWord inBits
  have hm : i ∈ inSector x ↔ x i ≠ 0 := by simp [inSector]
  generalize he : x i = k at hm ⊢
  fin_cases k <;> simp_all

theorem outWord_bits (x : ι → B) : outWord (outSector x) (outBits x) = x := by
  funext i
  unfold outWord outBits
  have hm : i ∈ outSector x ↔ x i = 2 := by simp [outSector]
  generalize he : x i = k at hm ⊢
  fin_cases k <;> simp_all

omit [Fintype ι] in
theorem inWord_inj (S : Finset ι) : Function.Injective (inWord S) := by
  intro x y he
  funext i
  have h := congrFun he i.1
  unfold inWord at h
  rw [dite_eq_left i.2,dite_eq_left i.2] at h
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem outWord_inj (S : Finset ι) : Function.Injective (outWord S) := by
  intro x y he
  funext i
  have h := congrFun he i.1
  unfold outWord at h
  rw [dite_eq_right (Finset.mem_sdiff.mp i.2).2,
    dite_eq_right (Finset.mem_sdiff.mp i.2).2] at h
  cases hx : x i <;> cases hy : y i <;> simp_all

noncomputable def inputEquiv : (Σ S : Finset ι, Spin S) ≃ (ι → A) :=
  Equiv.ofBijective (fun p => inWord p.1 p.2) (by
    constructor
    · rintro ⟨S,x⟩ ⟨T,y⟩ h
      change inWord S x = inWord T y at h
      have hst := (inSector_word S x).symm.trans ((congrArg inSector h).trans (inSector_word T y))
      subst T
      rw [inWord_inj S h]
    · intro x
      exact ⟨⟨inSector x,inBits x⟩,inWord_bits x⟩)

noncomputable def outputEquiv : (Σ S : Finset ι, Spin (Finset.univ \ S)) ≃ (ι → B) :=
  Equiv.ofBijective (fun p => outWord p.1 p.2) (by
    constructor
    · rintro ⟨S,x⟩ ⟨T,y⟩ h
      change outWord S x = outWord T y at h
      have hst := (outSector_word S x).symm.trans ((congrArg outSector h).trans (outSector_word T y))
      subst T
      rw [outWord_inj S h]
    · intro x
      exact ⟨⟨outSector x,outBits x⟩,outWord_bits x⟩)

def fromBit (x : Bool) : E := if x then 1 else 0

theorem fromBit_inj : Function.Injective fromBit := by
  intro a b h
  cases a <;> cases b <;> simp_all [fromBit]

def environmentEquiv : Spin (Finset.univ : Finset ι) ≃ (ι → E) where
  toFun x i := fromBit (x ⟨i,Finset.mem_univ i⟩)
  invFun y i := decide (y i.1 = 1)
  left_inv x := by
    funext i
    change decide (fromBit (x i)=1) = x i
    cases x i <;> simp [fromBit]
  right_inv x := by
    funext i
    change fromBit (decide (x i=1)) = x i
    generalize x i=k
    fin_cases k <;> simp [fromBit]

noncomputable def ca : ℂ := (symmetricAmplitude : ℂ)

theorem ca_sq : ca*ca = (1/2 : ℂ) := by
  have h : symmetricAmplitude*symmetricAmplitude = (1/2 : ℝ) := by
    nlinarith [symmetricAmplitude_sq]
  unfold ca
  rw [← Complex.ofReal_mul, h]
  norm_num

theorem coeff_env_zero (x y : Bool) :
    environmentCoeff ca (fromBit x) (fromBit y) 0 0 = if x=y then (1/2:ℂ) else 0 := by
  cases x <;> cases y <;> simp [environmentCoeff,amp,fromBit,ca_sq]

theorem coeff_env_nonzero (x y i j : Bool) :
    environmentCoeff ca (fromBit x) (fromBit y) (if i then 2 else 1) (if j then 2 else 1) =
      if x=i ∧ y=j then (1:ℂ) else 0 := by
  cases x <;> cases y <;> cases i <;> cases j <;>
    simp [environmentCoeff,amp,fromBit]

theorem coeff_rec_zero (x y : Bool) :
    receiverCoeff ca (if x then 1 else 0) (if y then 1 else 0) 0 0 =
      if x=y then (1/2:ℂ) else 0 := by
  cases x <;> cases y <;> simp [receiverCoeff,amp,ca_sq]

theorem coeff_rec_nonzero (i j : Bool) :
    receiverCoeff ca 2 2 (if i then 2 else 1) (if j then 2 else 1) =
      if i=j then (1:ℂ) else 0 := by
  cases i <;> cases j <;> simp [receiverCoeff,amp]

#print axioms inputEquiv
#print axioms coeff_env_nonzero
end PlatypusPhysicalSectors
