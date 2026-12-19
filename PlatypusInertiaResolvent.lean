module
public import PlatypusInertiaLayerCake

@[expose] public section
namespace PlatypusInertiaResolvent
open Matrix PlatypusInertiaDiagonal PlatypusInertiaHermitian PlatypusInertiaLayerCake
open MeasureTheory
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev CMat (ι : Type*) := Matrix ι ι ℂ

omit [Fintype ι] [DecidableEq ι] in
theorem smul_hermitian {A : CMat ι} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • A).IsHermitian :=
  hA.smul (by change star (c : ℂ) = _; simp)

theorem inertia_pos_smul {A : CMat ι} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c) :
    Nat.card (Pos (smul_hermitian hA c).eigenvalues) = Nat.card (Pos hA.eigenvalues) := by
  let r : ℂ := (Real.sqrt c : ℂ)
  have hr : r ≠ 0 := by
    dsimp [r]
    exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  have hrs : r * r = (c : ℂ) := by
    dsimp [r]
    exact_mod_cast (show Real.sqrt c * Real.sqrt c = c by rw [← pow_two, Real.sq_sqrt hc.le])
  have hstar : star r = r := by simp [r]
  let S : CMat ι := r • 1
  let T : CMat ι := r⁻¹ • 1
  have hST : S * T = 1 := by
    simp [S, T, smul_smul, hr]
  have hTS : T * S = 1 := by
    simp [S, T, smul_smul, hr]
  refine inertia_positive_card (smul_hermitian hA c) hA S T hST hTS ?_
  simp [S, Matrix.conjTranspose_smul, hstar, smul_smul, hrs]

noncomputable def pencil (A C : CMat ι) (t : ℝ) := ((t⁻¹ : ℝ) : ℂ) • A - C

omit [Fintype ι] [DecidableEq ι] in
theorem pencil_hermitian {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t : ℝ) : (pencil A C t).IsHermitian :=
  (smul_hermitian hA t⁻¹).sub hC

theorem whiten_pencil {A C R S : CMat ι} (hC : C = Rᴴ * R) (hSR : S * R = 1) (t : ℝ) :
    pencil A C t = Rᴴ * pencil (Sᴴ * A * S) 1 t * R := by
  have hh := congrArg Matrix.conjTranspose hSR
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hh
  have hc : Rᴴ * (Sᴴ * A * S) * R = A := by
    calc
      _ = (Rᴴ * Sᴴ) * A * (S * R) := by simp only [mul_assoc]
      _ = _ := by simp [hh, hSR]
  rw [pencil, pencil, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hc,
    mul_one, ← hC]

omit [Fintype ι] in
theorem pencil_eq_scaled_shift (A : CMat ι) {t : ℝ} (ht : 0 < t) :
    pencil A 1 t = ((t⁻¹ : ℝ) : ℂ) • (A - (t : ℂ) • 1) := by
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [pencil, smul_sub, smul_smul, Complex.ofReal_inv, inv_mul_cancel₀ hn, one_smul]

theorem whiten_inertia {A C R S : CMat ι}
    (hA : A.PosSemidef) (hC : C.IsHermitian) (hfac : C = Rᴴ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) {t : ℝ} (ht : 0 < t) :
    Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) =
      Nat.card (Pos (shifted_hermitian (hA.conjTranspose_mul_mul_same S).isHermitian t).eigenvalues) := by
  let B := Sᴴ * A * S
  have hB : B.IsHermitian := (hA.conjTranspose_mul_mul_same S).isHermitian
  have hp : (pencil B 1 t).IsHermitian := pencil_hermitian hB Matrix.isHermitian_one t
  refine (inertia_positive_card (pencil_hermitian hA.isHermitian hC t) hp
    R S hRS hSR (whiten_pencil hfac hSR t)).trans ?_
  let H := shifted_hermitian hB t
  have he := inertia_pos_smul H (inv_pos.mpr ht)
  have hh := pencil_eq_scaled_shift B ht
  -- The projection is independent of the chosen proof of Hermiticity.
  exact (inertia_positive_card hp (smul_hermitian H t⁻¹)
    1 1 (by simp) (by simp) (by simpa using hh)).trans he

omit [DecidableEq ι] in
theorem trace_whiten (A S : CMat ι) :
    (Sᴴ * A * S).trace = (A * (S * Sᴴ)).trace := by
  rw [mul_assoc, Matrix.trace_mul_comm Sᴴ, mul_assoc]

/-- Girardi's first inertia integral, parameterized by an explicit
invertible factor of C. The trace uses the factorization's inverse. -/
theorem whitened_lintegral {A C R S : CMat ι}
    (hA : A.PosSemidef) (hC : C.IsHermitian) (hfac : C = Rᴴ * R)
    (hRS : R * S = 1) (hSR : S * R = 1) :
    (∫⁻ t : ℝ, if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) : ℝ≥0∞) else 0) =
      ENNReal.ofReal ((A * (S * Sᴴ)).trace.re) := by
  classical
  let B := Sᴴ * A * S
  have hB : B.PosSemidef := hA.conjTranspose_mul_mul_same S
  have hh := shifted_inertia_lintegral hB.isHermitian
  have heq : (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC t).eigenvalues) : ℝ≥0∞) else 0) =
    (fun t : ℝ => if 0 < t then
      (Nat.card (Pos (shifted_hermitian hB.isHermitian t).eigenvalues) : ℝ≥0∞) else 0) := by
    funext t
    by_cases ht : 0 < t
    · simp only [ht, ite_true, whiten_inertia hA hC hfac hRS hSR ht]
    · simp [ht]
  rw [heq, hh, ← trace_whiten]
  change _ = ENNReal.ofReal B.trace.re
  rw [hB.isHermitian.trace_eq_sum_eigenvalues]
  unfold PlatypusTestingCurve.posTrace
  congr 1
  change _ = Complex.reAddGroupHom (∑ i, _)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [max_eq_right (hB.eigenvalues_nonneg i)]
  rfl

theorem factor_posDef {C : CMat ι} (hC : C.PosDef) :
    ∃ R S : CMat ι, C = Rᴴ * R ∧ R * S = 1 ∧ S * R = 1 := by
  let U : CMat ι := hC.isHermitian.eigenvectorUnitary
  let d : ι → ℂ := fun i => (Real.sqrt (hC.isHermitian.eigenvalues i) : ℂ)
  let D := Matrix.diagonal d
  let E := Matrix.diagonal (fun i => (d i)⁻¹)
  have hd0 (i : ι) : d i ≠ 0 := by
    dsimp [d]
    exact_mod_cast (Real.sqrt_pos.2 (hC.eigenvalues_pos i)).ne'
  have hDE : D * E = 1 := by
    simp [D, E, hd0]
  have hED : E * D = 1 := by
    simp [D, E, hd0]
  have hD : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    simp [d]
  have hDsq : D * D = Matrix.diagonal (fun i => (hC.isHermitian.eigenvalues i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    dsimp [d]
    exact_mod_cast (show Real.sqrt (hC.isHermitian.eigenvalues i) *
      Real.sqrt (hC.isHermitian.eigenvalues i) = hC.isHermitian.eigenvalues i by
        rw [← pow_two, Real.sq_sqrt (hC.eigenvalues_pos i).le])
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hC.isHermitian.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary
  refine ⟨D * Uᴴ, U * E, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD]
    have hm : U * D * (D * Uᴴ) = U * (D * D) * Uᴴ := by simp only [mul_assoc]
    rw [hm, hDsq]
    simpa only [U, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hC.isHermitian.spectral_theorem
  · rw [mul_assoc, ← mul_assoc Uᴴ U E, hU, one_mul, hDE]
  · rw [mul_assoc, ← mul_assoc E D Uᴴ, hED, one_mul, hU']

theorem factor_inverse {C R S : CMat ι} (hfac : C = Rᴴ * R) (hRS : R * S = 1) :
    C⁻¹ = S * Sᴴ := by
  apply Matrix.inv_eq_right_inv
  have hadj := congrArg Matrix.conjTranspose hRS
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hadj
  rw [hfac, mul_assoc, ← mul_assoc R S Sᴴ, hRS, one_mul]
  exact mul_eq_one_comm.mp hadj

/-- Girardi's first lemma in nonnegative integral form, with no
factorization or eigenbasis hypotheses in the statement. -/
theorem inertia_resolvent {A C : CMat ι} (hA : A.PosSemidef) (hC : C.PosDef) :
    (∫⁻ t : ℝ, if 0 < t then
      (Nat.card (Pos (pencil_hermitian hA.isHermitian hC.isHermitian t).eigenvalues) : ℝ≥0∞) else 0) =
      ENNReal.ofReal ((A * C⁻¹).trace.re) := by
  obtain ⟨R, S, hf, hrs, hsr⟩ := factor_posDef hC
  rw [factor_inverse hf hrs]
  exact whitened_lintegral hA hC.isHermitian hf hrs hsr

#print axioms factor_posDef
#print axioms inertia_resolvent
#print axioms inertia_pos_smul
#print axioms whiten_inertia
#print axioms whitened_lintegral
end PlatypusInertiaResolvent
