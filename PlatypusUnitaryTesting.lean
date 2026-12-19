module
public import PlatypusSpectralEffects

@[expose] public section
namespace PlatypusUnitaryTesting
open PlatypusSpectralEffects Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def Col (U : Matrix ι ι ℂ) (k : ι) : ι → ℂ := fun i => U i k

def ColumnsOrthonormal (U : Matrix ι ι ℂ) : Prop :=
  ∀ k l, overlap (Col U k) (Col U l) = if k = l then 1 else 0

def RowsComplete (U : Matrix ι ι ℂ) : Prop :=
  ∀ i j, (∑ k, U i k * star (U j k)) = if i = j then 1 else 0

def expansion (U : Matrix ι ι ℂ) (e : ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => ∑ k, (e k : ℂ) * U i k * star (U j k)

omit [DecidableEq ι] in
theorem self_overlap (v : ι → ℂ) : overlap v v = (sqNorm v : ℂ) := by
  unfold overlap sqNorm
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ) (v i) * v i = (Complex.normSq (v i) : ℂ)
  rw [mul_comm, Complex.mul_conj]

theorem parseval_from_rows (U : Matrix ι ι ℂ) (hU : RowsComplete U) (x : ι → ℂ) :
    ∑ k, Complex.normSq (overlap (Col U k) x) = sqNorm x := by
  have hex : (fun i j => ∑ k, ((1 : ℝ) : ℂ) * Col U k i * star (Col U k j)) =
      (1 : Matrix ι ι ℂ) := by
    ext i j
    simpa only [Complex.ofReal_one, one_mul, Col, Matrix.one_apply] using hU i j
  have he := quad_of_weighted_projectors (fun _ : ι => (1 : ℝ)) (Col U) x
  simp only [hex, one_mul] at he
  rw [← he]
  unfold quad
  have h (i : ι) : (∑ j, star (x i) * (1 : Matrix ι ι ℂ) i j * x j) = star (x i) * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  simp_rw [h]
  change (overlap x x).re = _
  rw [self_overlap, Complex.ofReal_re]

theorem effect_max_of_unitary (U : Matrix ι ι ℂ)
    (hc : ColumnsOrthonormal U) (hr : RowsComplete U) (e : ι → ℝ) :
    IsGreatest {z : ℝ | ∃ P : Matrix ι ι ℂ, Effect P ∧ z = pairing (expansion U e) P}
      (PlatypusTestingCurve.posTrace e) := by
  refine effect_max_of_frame e (Col U) (fun k => ?_) hc
    (fun x => (parseval_from_rows U hr x).le)
  have h := hc k k
  simp only [self_overlap, ite_true] at h
  exact_mod_cast h

omit [DecidableEq ι] in
theorem pair_pencil (A B P : Matrix ι ι ℂ) (t : ℝ) :
    pairing ((t : ℂ) • A - B) P = t * pairing A P - pairing B P := by
  unfold pairing
  have hc : (∑ i, ∑ j, (((t : ℂ) • A - B) i j) * P j i) =
      (t : ℂ) * (∑ i, ∑ j, A i j * P j i) - (∑ i, ∑ j, B i j * P j i) := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
      mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hc, Complex.sub_re]
  simp [Complex.mul_re]

/-- A pointwise unitary diagonalization of the Hermitian pencil gives the entire
testing curve. The supplied diagonalizing unitary can vary arbitrarily with t. -/
theorem curve_of_pencil (A B : Matrix ι ι ℂ) (U : ℝ → Matrix ι ι ℂ) (e : ℝ → ι → ℝ)
    (hc : ∀ t, ColumnsOrthonormal (U t)) (hr : ∀ t, RowsComplete (U t))
    (hs : ∀ t : ℝ, (t : ℂ) • A - B = expansion (U t) (e t)) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val)
      (fun t => PlatypusTestingCurve.posTrace (e t)) := by
  intro t
  have h := effect_max_of_unitary (U t) (hc t) (hr t) (e t)
  rw [← hs t] at h
  simp only [pair_pencil] at h
  convert h using 1
  ext z
  constructor
  · rintro ⟨⟨P, hP⟩, hz⟩
    exact ⟨P, hP, hz⟩
  · rintro ⟨P, hP, hz⟩
    exact ⟨⟨P, hP⟩, hz⟩

open Matrix

theorem rows_of_mul_adjoint (U : Matrix ι ι ℂ) (h : U * Uᴴ = 1) : RowsComplete U := by
  intro i j
  have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hj

theorem cols_of_adjoint_mul (U : Matrix ι ι ℂ) (h : Uᴴ * U = 1) :
    ColumnsOrthonormal U := by
  intro i j
  have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simpa only [overlap, Col, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply] using hj

theorem expansion_eq_conjugate (U : Matrix ι ι ℂ) (e : ι → ℝ) :
    expansion U e = U * Matrix.diagonal (fun k => (e k : ℂ)) * Uᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [expansion, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (e k : ℂ) (U i k)]

/-- Standard matrix interface: callers only supply a unitary diagonalization,
rather than a coordinate frame or a Parseval inequality. -/
theorem curve_of_diagonalization (A B : Matrix ι ι ℂ)
    (U : ℝ → Matrix ι ι ℂ) (e : ℝ → ι → ℝ)
    (hc : ∀ t, (U t)ᴴ * U t = 1) (hr : ∀ t, U t * (U t)ᴴ = 1)
    (hs : ∀ t : ℝ, (t : ℂ) • A - B =
      U t * Matrix.diagonal (fun k => (e t k : ℂ)) * (U t)ᴴ) :
    PlatypusTestingCurve.IsCurve
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing A q.val)
      (fun q : {P : Matrix ι ι ℂ // Effect P} => pairing B q.val)
      (fun t => PlatypusTestingCurve.posTrace (e t)) :=
  curve_of_pencil A B U e
    (fun t => cols_of_adjoint_mul _ (hc t))
    (fun t => rows_of_mul_adjoint _ (hr t))
    (fun t => (hs t).trans (expansion_eq_conjugate _ _).symm)

omit [DecidableEq ι] in
theorem pairing_probability_of_expansion (U : Matrix ι ι ℂ) (e : ι → ℝ)
    (hv : ∀ k, sqNorm (Col U k) = 1)
    (he : ∀ k, 0 ≤ e k) (ht : ∑ k, e k = 1)
    (P : Matrix ι ι ℂ) (hP : Effect P) :
    pairing (expansion U e) P ∈ Icc (0:ℝ) 1 := by
  change pairing (fun i j => ∑ k, (e k : ℂ) * Col U k i * star (Col U k j)) P ∈ _
  rw [projector_pairing]
  refine ⟨Finset.sum_nonneg (fun k _ => mul_nonneg (he k) (diag_test hP (hv k)).1), ?_⟩
  calc
    _ ≤ ∑ k, e k * 1 := Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (diag_test hP (hv k)).2 (he k)
    _ = 1 := by simpa only [mul_one] using ht

theorem cols_normalized (U : Matrix ι ι ℂ) (hc : ColumnsOrthonormal U) (k : ι) :
    sqNorm (Col U k) = 1 := by
  have h := hc k k
  simp only [self_overlap, ite_true] at h
  exact_mod_cast h

#print axioms pairing_probability_of_expansion
#print axioms cols_normalized
#print axioms curve_of_diagonalization
#print axioms expansion_eq_conjugate
#print axioms parseval_from_rows
#print axioms effect_max_of_unitary
#print axioms pair_pencil
#print axioms curve_of_pencil
end PlatypusUnitaryTesting
