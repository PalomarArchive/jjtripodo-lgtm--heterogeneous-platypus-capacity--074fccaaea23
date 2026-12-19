module
public import PlatypusSymmetricEntropyLimit

@[expose] public section
namespace PlatypusDiagonalFunctional
open Matrix Finset PlatypusMatrixLogWeights PlatypusUnitaryTesting PlatypusHockeyScaling
open PlatypusFrenkelEntropy PlatypusFrenkelMidpoint PlatypusMidpointProfile PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rd (p : ι → ℝ) : Matrix ι ι ℂ := diagonal (fun i => (p i : ℂ))

omit [Fintype ι] in
theorem rd_psd {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) : (rd p).PosSemidef := by
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => Complex.zero_le_real.mpr (hp i))

theorem rd_trace (p : ι → ℝ) : (rd p).trace = ∑ i, (p i : ℂ) := by
  simp [rd]

theorem rd_trace_mul (p q : ι → ℝ) : (rd p * rd q).trace.re = ∑ i, p i * q i := by
  rw [show rd p * rd q = rd (fun i => p i*q i) by simp [rd, Complex.ofReal_mul], rd_trace]
  simp

theorem spectral_diagonal (p : ι → ℝ) (h : (rd p).IsHermitian) (f : ℝ → ℝ) :
    spectralMatrix h f = rd (f ∘ p) := by
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  let D (g : ℝ → ℝ) : Matrix ι ι ℂ := rd (g ∘ h.eigenvalues)
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hU' : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self h.eigenvectorUnitary
  have hv (g : ℝ → ℝ) : spectralMatrix h g = U * D g * Uᴴ :=
    expansion_eq_conjugate U _
  have hp : rd p * U = U * D id := by
    conv_lhs => lhs; rw [← spectralMatrix_id h, hv]
    simp [mul_assoc, hU]
  have hentry (i j : ι) : (p i : ℂ) * U i j = U i j * (h.eigenvalues j : ℂ) := by
    have he := congrArg (fun X : Matrix ι ι ℂ => X i j) hp
    simpa [D,rd,diagonal_mul,mul_diagonal] using he
  have he : U * D f = rd (f ∘ p) * U := by
    ext i j
    simp only [D,rd,diagonal_mul,mul_diagonal,Function.comp_apply]
    by_cases hu : U i j = 0
    · simp [hu]
    · have heq : (p i : ℂ) = (h.eigenvalues j : ℂ) := by
        apply mul_right_cancel₀ hu
        simpa only [mul_comm (U i j) _] using hentry i j
      have hr := Complex.ofReal_injective heq
      rw [hr,mul_comm]
      rfl
  rw [hv, he, mul_assoc,hU',mul_one]

theorem positiveTrace_diagonal (p : ι → ℝ) (h : (rd p).IsHermitian) :
    positiveTrace h = ∑ i, max 0 (p i) := by
  have hc := congrArg (fun M : Matrix ι ι ℂ => M.trace.re)
    (spectral_diagonal p h (fun x => max 0 x))
  rw [rd_trace] at hc
  simp only [Complex.re_sum,Complex.ofReal_re] at hc
  change _ = ∑ i, max 0 (p i) at hc
  rw [← hc]
  let U : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self h.eigenvectorUnitary
  have hv : spectralMatrix h (fun x => max 0 x) =
      U * rd (fun i => max 0 (h.eigenvalues i)) * Uᴴ :=
    expansion_eq_conjugate U _
  rw [hv, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul,rd_trace]
  simp [positiveTrace, PlatypusTestingCurve.posTrace]

#print axioms spectral_diagonal
#print axioms positiveTrace_diagonal
end PlatypusDiagonalFunctional
