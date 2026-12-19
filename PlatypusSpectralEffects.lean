module
public import PlatypusTestingCurve
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

@[expose] public section
namespace PlatypusSpectralEffects
open Set
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

def quad (P : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * P i j * v j

def sqNorm (v : ι → ℂ) : ℝ := ∑ i, Complex.normSq (v i)

def Effect (P : Matrix ι ι ℂ) : Prop :=
  ∀ v, (quad P v).re ∈ Icc 0 (sqNorm v)

def pairing (H P : Matrix ι ι ℂ) : ℝ :=
  (∑ i, ∑ j, H i j * P j i).re

theorem diag_test {P : Matrix ι ι ℂ} (hP : Effect P) {v : ι → ℂ}
    (hv : sqNorm v = 1) : (quad P v).re ∈ Icc (0:ℝ) 1 :=
  hv ▸ hP v

theorem projector_pairing {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (P : Matrix ι ι ℂ) :
    pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P =
      ∑ k, e k * (quad P (v k)).re := by
  classical
  unfold pairing quad
  have heq : (∑ i, ∑ j, (∑ k, (e k : ℂ) * v k i * star (v k j)) * P j i) =
      ∑ k, (e k : ℂ) * (∑ i, ∑ j, star (v k i) * P i j * v k j) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [heq]
  change Complex.reAddGroupHom (∑ k, _) = _
  rw [map_sum]
  simp [Complex.mul_re]

/-- Every matrix effect is bounded by the positive spectral sum, once an
explicit normalized spectral expansion is supplied. Does not require that
the tested effect commute with the expansion. -/
theorem effect_upper_of_expansion {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (hv : ∀ k, sqNorm (v k) = 1) (P : Matrix ι ι ℂ) (hP : Effect P) :
    pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P ≤
      PlatypusTestingCurve.posTrace e := by
  rw [projector_pairing]
  exact Finset.sum_le_sum fun k _ =>
    PlatypusTestingCurve.mul_le_positive _ _ (diag_test hP (hv k))


def overlap (u x : ι → ℂ) : ℂ := ∑ i, star (u i) * x i

theorem quad_of_weighted_projectors {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (u : κ → ι → ℂ) (x : ι → ℂ) :
    (quad (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) x).re =
      ∑ k, w k * Complex.normSq (overlap (u k) x) := by
  classical
  have h k : star (overlap (u k) x) = ∑ i, star (x i) * u k i := by
    simp [overlap, star_sum, star_mul]
  have hc : quad (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) x =
      ∑ k, (w k : ℂ) * (overlap (u k) x * star (overlap (u k) x)) := by
    unfold quad
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; intro j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [h]
    simp only [overlap, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hc]
  change Complex.reAddGroupHom (∑ k, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change ((w k : ℂ) * (overlap (u k) x * (starRingEnd ℂ) (overlap (u k) x))).re = _
  rw [Complex.mul_conj]
  simp [Complex.mul_re]

theorem weightedProjectors_effect {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (u : κ → ι → ℂ) (hw : ∀ k, w k ∈ Icc (0:ℝ) 1)
    (hBessel : ∀ x, ∑ k, Complex.normSq (overlap (u k) x) ≤ sqNorm x) :
    Effect (fun i j => ∑ k, (w k : ℂ) * u k i * star (u k j)) := by
  intro x
  rw [quad_of_weighted_projectors]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (hw k).1 (Complex.normSq_nonneg _)), ?_⟩
  exact (Finset.sum_le_sum fun k _ => by
    simpa using mul_le_mul_of_nonneg_right (hw k).2 (Complex.normSq_nonneg (overlap (u k) x))).trans (hBessel x)


/-- The supremum over all matrix effects is attained by the positive
spectral projector. The supplied spectral frame needs only normalization,
orthogonality, and the Bessel bound; completeness is not required. -/
theorem effect_max_of_frame {κ : Type*} [Fintype κ] (e : κ → ℝ) (v : κ → ι → ℂ)
    (hv : ∀ k, sqNorm (v k) = 1)
    [DecidableEq κ]
    (hOrth : ∀ k l, overlap (v k) (v l) = if k = l then 1 else 0)
    (hBessel : ∀ x, ∑ k, Complex.normSq (overlap (v k) x) ≤ sqNorm x) :
    IsGreatest {z : ℝ | ∃ P : Matrix ι ι ℂ, Effect P ∧
      z = pairing (fun i j => ∑ k, (e k : ℂ) * v k i * star (v k j)) P}
      (PlatypusTestingCurve.posTrace e) := by
  classical
  constructor
  · let w : κ → ℝ := fun k => if 0 ≤ e k then 1 else 0
    let P : Matrix ι ι ℂ := fun i j => ∑ k, (w k : ℂ) * v k i * star (v k j)
    have hw : ∀ k, w k ∈ Icc (0:ℝ) 1 := by
      intro k
      dsimp only [w]
      split <;> norm_num
    refine ⟨P, weightedProjectors_effect w v hw hBessel, ?_⟩
    rw [projector_pairing]
    unfold PlatypusTestingCurve.posTrace
    apply Finset.sum_congr rfl
    intro k _
    have hquad : (quad P (v k)).re = w k := by
      dsimp only [P]
      rw [quad_of_weighted_projectors, Finset.sum_eq_single k]
      · simp [hOrth]
      · intro l _ hl
        simp [hOrth l k, hl]
      · simp
    rw [hquad]
    dsimp only [w]
    split_ifs with he
    · simp [max_eq_right he]
    · simp [max_eq_left (le_of_not_ge he)]
  · rintro _ ⟨P, hP, rfl⟩
    exact effect_upper_of_expansion e v hv P hP

#print axioms effect_max_of_frame

#print axioms quad_of_weighted_projectors
#print axioms weightedProjectors_effect

#print axioms projector_pairing
#print axioms effect_upper_of_expansion
end PlatypusSpectralEffects
