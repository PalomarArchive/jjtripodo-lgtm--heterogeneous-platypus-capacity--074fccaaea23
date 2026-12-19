module

public import PhysicalBiasedChannel
public import PhysicalBiasedCoherentUpper

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusChannel PlatypusConcreteBudget PlatypusTraceExpVariational
open scoped ComplexOrder

def inputFlipHet : A ≃ A := Equiv.swap 1 2
def receiverFlipHet : B ≃ B := Equiv.swap 0 1
def environmentFlipHet : E ≃ E := Equiv.swap 0 1

theorem amp_flipHet (p : ℝ) (b : B) (e : E) (i : A) :
    ampHet (1-p) (receiverFlipHet b) (environmentFlipHet e) (inputFlipHet i) =
      ampHet p b e i := by
  fin_cases b <;> fin_cases e <;> fin_cases i <;>
    norm_num [ampHet,inputFlipHet,receiverFlipHet,environmentFlipHet,Equiv.swap_apply_def]

theorem receiverCoeff_flipHet (p : ℝ) (b b' : B) (i j : A) :
    receiverCoeffHet (1-p) (receiverFlipHet b) (receiverFlipHet b') (inputFlipHet i) (inputFlipHet j) =
      receiverCoeffHet p b b' i j := by
  unfold receiverCoeffHet
  rw [← environmentFlipHet.bijective.sum_comp]
  simp only [amp_flipHet]

theorem environmentCoeff_flipHet (p : ℝ) (b b' : E) (i j : A) :
    environmentCoeffHet (1-p) (environmentFlipHet b) (environmentFlipHet b') (inputFlipHet i) (inputFlipHet j) =
      environmentCoeffHet p b b' i j := by
  unfold environmentCoeffHet
  rw [← receiverFlipHet.bijective.sum_comp]
  simp only [amp_flipHet]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def chooseFlipHet {α : Type*} (flip : α ≃ α) (yes : Bool) : α ≃ α :=
  if yes then flip else Equiv.refl α

def wordFlipHet {α : Type*} (flip : α ≃ α) (mask : ι → Bool) : (ι → α) ≃ (ι → α) :=
  Equiv.piCongrRight (fun i => chooseFlipHet flip (mask i))

def paramFlipHet (p : ι → ℝ) (mask : ι → Bool) : ι → ℝ :=
  fun i => if mask i then 1-p i else p i

theorem receiver_flipHet (p : ι → ℝ) (mask : ι → Bool)
    (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.submatrix
      (receiverHet (paramFlipHet p mask)
        (ρ.submatrix (wordFlipHet inputFlipHet mask).symm (wordFlipHet inputFlipHet mask).symm) :
        Matrix (ι → B) (ι → B) ℂ)
      (wordFlipHet receiverFlipHet mask) (wordFlipHet receiverFlipHet mask) =
        (receiverHet p ρ : Matrix (ι → B) (ι → B) ℂ) := by
  ext b b'
  change receiverHet (paramFlipHet p mask)
    (ρ.submatrix (wordFlipHet inputFlipHet mask).symm (wordFlipHet inputFlipHet mask).symm)
    (wordFlipHet receiverFlipHet mask b) (wordFlipHet receiverFlipHet mask b') =
      receiverHet p ρ b b'
  unfold receiverHet
  conv_lhs => rw [← (wordFlipHet inputFlipHet mask).bijective.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← (wordFlipHet inputFlipHet mask).bijective.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases hi : mask i <;>
    simp [wordFlipHet,chooseFlipHet,paramFlipHet,hi,receiverCoeff_flipHet]

theorem environment_flipHet (p : ι → ℝ) (mask : ι → Bool)
    (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.submatrix
      (environmentHet (paramFlipHet p mask)
        (ρ.submatrix (wordFlipHet inputFlipHet mask).symm (wordFlipHet inputFlipHet mask).symm) :
        Matrix (ι → E) (ι → E) ℂ)
      (wordFlipHet environmentFlipHet mask) (wordFlipHet environmentFlipHet mask) =
        (environmentHet p ρ : Matrix (ι → E) (ι → E) ℂ) := by
  ext b b'
  change environmentHet (paramFlipHet p mask)
    (ρ.submatrix (wordFlipHet inputFlipHet mask).symm (wordFlipHet inputFlipHet mask).symm)
    (wordFlipHet environmentFlipHet mask b) (wordFlipHet environmentFlipHet mask b') =
      environmentHet p ρ b b'
  unfold environmentHet
  conv_lhs => rw [← (wordFlipHet inputFlipHet mask).bijective.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← (wordFlipHet inputFlipHet mask).bijective.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases hi : mask i <;>
    simp [wordFlipHet,chooseFlipHet,paramFlipHet,hi,environmentCoeff_flipHet]


#print axioms receiver_flipHet
#print axioms environment_flipHet
theorem coherentNats_flipHet (p : ι → ℝ) (mask : ι → Bool)
    {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    biasedCoherentNats (paramFlipHet p mask)
      (hρ.submatrix (wordFlipHet inputFlipHet mask).symm) =
        biasedCoherentNats p hρ := by
  let w := wordFlipHet inputFlipHet mask
  let ρ' := ρ.submatrix w.symm w.symm
  have hρ' : ρ'.PosSemidef := hρ.submatrix w.symm
  let a := (receiver_psdHet (paramFlipHet p mask) hρ').isHermitian
  let b := (receiver_psdHet p hρ).isHermitian
  let e := (environment_psdHet (paramFlipHet p mask) hρ').isHermitian
  let f := (environment_psdHet p hρ).isHermitian
  let wR := wordFlipHet receiverFlipHet mask
  let wE := wordFlipHet environmentFlipHet mask
  have hr := entropy_reindex a wR ((receiver_psdHet (paramFlipHet p mask) hρ').submatrix wR).isHermitian
  have he := entropy_reindex e wE ((environment_psdHet (paramFlipHet p mask) hρ').submatrix wE).isHermitian
  have hr' := PlatypusOneSiteBudget.entropy_congr
    ((receiver_psdHet (paramFlipHet p mask) hρ').submatrix wR).isHermitian b (receiver_flipHet p mask ρ)
  have he' := PlatypusOneSiteBudget.entropy_congr
    ((environment_psdHet (paramFlipHet p mask) hρ').submatrix wE).isHermitian f (environment_flipHet p mask ρ)
  change matEntropy a - matEntropy e = matEntropy b - matEntropy f
  rw [← hr, ← he, hr', he']

noncomputable def normalizeBiasHet (p : ι → ℝ) : ι → ℝ :=
  paramFlipHet p (fun i => decide (p i < 1/2))

omit [Fintype ι] [DecidableEq ι] in
theorem normalizeBiasHet_range (p : ι → ℝ) (hp0 : ∀ i, 0 < p i) (hp1 : ∀ i, p i < 1) (i : ι) :
    normalizeBiasHet p i ∈ Set.Ico (1/2) 1 := by
  unfold normalizeBiasHet paramFlipHet
  by_cases hi : p i < 1/2
  · simp only [hi,decide_true,ite_true]
    exact ⟨by linarith, by linarith [hp0 i]⟩
  · simp only [hi,decide_false, Bool.false_eq_true, ite_false]
    exact ⟨le_of_not_gt hi,hp1 i⟩

#print axioms coherentNats_flipHet

end HeterogeneousPlatypus