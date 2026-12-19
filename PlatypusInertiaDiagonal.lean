module
public import PlatypusSpectralMeasure
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
namespace PlatypusInertiaDiagonal
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

noncomputable def form (e : ι → ℝ) (x : ι → ℂ) : ℝ :=
  ∑ i, e i * Complex.normSq (x i)

abbrev Pos (e : ι → ℝ) := {i : ι // 0 < e i}

noncomputable def posProj (e : ι → ℝ) : (ι → ℂ) →ₗ[ℂ] (Pos e → ℂ) where
  toFun x i := x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem form_nonpos_of_proj_zero (e : ι → ℝ) (x : ι → ℂ)
    (h : posProj e x = 0) : form e x ≤ 0 := by
  classical
  apply Finset.sum_nonpos
  intro i _
  by_cases hi : 0 < e i
  · have hz := congrFun h ⟨i, hi⟩
    change x i = 0 at hz
    simp [hz]
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Complex.normSq_nonneg _)

noncomputable def posIncl (e : ι → ℝ) : (Pos e → ℂ) →ₗ[ℂ] (ι → ℂ) := by
  classical
  exact {
    toFun := fun x i => if h : 0 < e i then x ⟨i, h⟩ else 0
    map_add' := fun x y => by ext i; by_cases hi : 0 < e i <;> simp [hi]
    map_smul' := fun c x => by ext i; by_cases hi : 0 < e i <;> simp [hi]
  }

theorem form_pos_on_positive_support (e : ι → ℝ) (x : Pos e → ℂ) (hx : x ≠ 0) :
    0 < form e (posIncl e x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply Finset.sum_pos' ?_ ⟨i.val, Finset.mem_univ _, ?_⟩
  · intro j _
    by_cases hj : 0 < e j
    · exact mul_nonneg hj.le (Complex.normSq_nonneg _)
    · have he : posIncl e x j = 0 := by simp [posIncl, hj]
      simp [he]
  · have he : posIncl e x i.val = x i := by simp [posIncl, i.prop]
    rw [he]
    exact mul_pos i.prop (Complex.normSq_pos.mpr hi)

theorem positive_card_le_of_form_le {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form e x ≤ form f (T x)) :
    Nat.card (Pos e) ≤ Nat.card (Pos f) := by
  classical
  let S := (posProj f).comp (T.comp (posIncl e))
  have hS : Function.Injective S := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    have hp := form_pos_on_positive_support e x hne
    have hz : posProj f (T (posIncl e x)) = 0 := hx
    have hn := form_nonpos_of_proj_zero f _ hz
    exact (not_lt_of_ge ((hT _).trans hn)) hp
  simpa [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
    (LinearMap.finrank_le_finrank_of_injective hS)

theorem positive_card_le {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form f (T x) = form e x) :
    Nat.card (Pos e) ≤ Nat.card (Pos f) :=
  positive_card_le_of_form_le T (fun x => (hT x).ge)

theorem positive_card_eq_of_equiv {e : ι → ℝ} {f : κ → ℝ}
    (T : (ι → ℂ) ≃ₗ[ℂ] (κ → ℂ)) (hT : ∀ x, form f (T x) = form e x) :
    Nat.card (Pos e) = Nat.card (Pos f) := by
  refine le_antisymm (positive_card_le T.toLinearMap hT) (positive_card_le T.symm.toLinearMap ?_)
  intro x
  simpa using (hT (T.symm x)).symm

#print axioms positive_card_le_of_form_le
#print axioms positive_card_le
#print axioms positive_card_eq_of_equiv
end PlatypusInertiaDiagonal
