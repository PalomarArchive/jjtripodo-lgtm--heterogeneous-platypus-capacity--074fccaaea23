module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace PlatypusBalancedQubit
open Matrix Finset

noncomputable def c : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

theorem c_sq : c * c = (1/2 : ℂ) := by
  unfold c
  rw [← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (by norm_num)]
  norm_num

noncomputable def had : Matrix Bool Bool ℂ := fun i j => if i && j then -c else c

theorem had_star : hadᴴ = had := by
  ext i j
  cases i <;> cases j <;> simp [had, c, Matrix.conjTranspose_apply]

theorem had_square : had * had = 1 := by
  ext i j
  cases i <;> cases j <;>
    norm_num [Matrix.mul_apply, Fintype.sum_bool, had, c_sq, Matrix.one_apply]

theorem had_balanced (p : Bool → ℂ) (b : Bool) :
    (had * diagonal p * had : Matrix Bool Bool ℂ) b b =
      ((1/2 : ℂ) * (p false + p true)) := by
  have hc := c_sq
  cases b <;> simp [Matrix.mul_apply, had] <;> linear_combination (p false + p true) * hc

theorem exists_balanced_unitary (M : Matrix Bool Bool ℂ) (hM : M.IsHermitian) :
    ∃ U : Matrix Bool Bool ℂ, Uᴴ * U = 1 ∧
      ∀ b : Bool, (U * M * Uᴴ : Matrix Bool Bool ℂ) b b = (1/2 : ℂ) * M.trace := by
  let V : Matrix Bool Bool ℂ := hM.eigenvectorUnitary
  have hl : Vᴴ * V = 1 := by
    simpa only [V, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hr : V * Vᴴ = 1 := by
    simpa only [V, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  let p : Bool → ℂ := fun b => (hM.eigenvalues b : ℂ)
  have hD : M = V * diagonal p * Vᴴ := by
    conv_lhs => rw [hM.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have htrace : M.trace = p false + p true := by
    conv_lhs => rw [hD]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hl, one_mul, Matrix.trace_diagonal, Fintype.sum_bool, add_comm]
  have hC : (had * Vᴴ) * M * (had * Vᴴ)ᴴ = had * diagonal p * had := by
    rw [hD, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, had_star]
    have h1 : Vᴴ * (V * diagonal p * Vᴴ) = diagonal p * Vᴴ := by
      rw [Matrix.mul_assoc V (diagonal p) Vᴴ]
      rw [← Matrix.mul_assoc Vᴴ V, hl, one_mul]
    have h2 : diagonal p * (Vᴴ * V) = diagonal p := by rw [hl, Matrix.mul_one]
    calc
      _ = (had * (Vᴴ * (V * diagonal p * Vᴴ))) * (V * had) := by rw [Matrix.mul_assoc had]
      _ = (had * (diagonal p * Vᴴ)) * (V * had) := by rw [h1]
      _ = had * ((diagonal p * (Vᴴ * V)) * had) := by simp only [Matrix.mul_assoc]
      _ = had * diagonal p * had := by rw [h2, Matrix.mul_assoc]
  refine ⟨had * Vᴴ, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, had_star]
    calc
      _ = V * ((had * had) * Vᴴ) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [had_square, one_mul, hr]
  · intro b
    rw [hC, htrace, had_balanced]
#print axioms exists_balanced_unitary
end PlatypusBalancedQubit
