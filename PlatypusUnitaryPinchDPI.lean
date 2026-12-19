module
public import PlatypusBinaryPinchBound

@[expose] public section
namespace PlatypusUnitaryPinchDPI
open Matrix Set
open PlatypusSpectralEffects PlatypusInertiaHermitian PlatypusFrenkelMidpoint
open PlatypusMatrixLogWeights PlatypusMidpointTail PlatypusFrenkelDPI
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem star_mulvec (U : Matrix ι ι ℂ) (x : ι → ℂ) :
    star (U *ᵥ x) = star x ᵥ* Uᴴ := by
  ext i
  simp only [Pi.star_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,star_sum,star_mul,
    Matrix.conjTranspose_apply]

omit [DecidableEq ι] in
theorem quad_conj (U P : Matrix ι ι ℂ) (x : ι → ℂ) :
    quad (Uᴴ*P*U) x = quad P (U *ᵥ x) := by
  rw [quad_dot,quad_dot,star_mulvec,Matrix.dotProduct_mulVec]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec]

theorem effect_conj {U P : Matrix ι ι ℂ} (hu : Uᴴ*U=1) (hp : Effect P) :
    Effect (Uᴴ*P*U) := by
  intro x
  rw [quad_conj]
  have hn : sqNorm (U *ᵥ x) = sqNorm x := by
    rw [← PlatypusReverseProfile.quad_identity,← PlatypusReverseProfile.quad_identity,
      ← quad_conj,mul_one,hu]
  rw [← hn]
  exact hp _

omit [DecidableEq ι] in
theorem midpoint_effect {P Q : Matrix ι ι ℂ} (hp : Effect P) (hq : Effect Q) :
    Effect (midpoint P Q) := by
  intro x
  rw [quad_midpoint]
  exact ⟨by linarith [(hp x).1,(hq x).1],by linarith [(hp x).2,(hq x).2]⟩

omit [DecidableEq ι] in
theorem pinch_effect_pair (U A P : Matrix ι ι ℂ) :
    pairing A (midpoint P (Uᴴ*P*U)) = pairing (midpoint A (U*A*Uᴴ)) P := by
  have hc : pairing A (Uᴴ*P*U) = pairing (U*A*Uᴴ) P := by
    rw [pairing_trace,pairing_trace]
    simp only [←mul_assoc]
    rw [Matrix.trace_mul_comm (A*Uᴴ*P) U]
    simp only [mul_assoc]
  have hp : pairing A (midpoint P (Uᴴ*P*U)) =
      (pairing A P + pairing A (Uᴴ*P*U))/2 := by
    simp only [pairing_trace,Matrix.trace_mul_comm A]
    simp only [← pairing_trace]
    exact pairing_midpoint _ _ _
  rw [hp,hc,pairing_midpoint]

theorem pinch_trace (U A : Matrix ι ι ℂ) (hu : Uᴴ*U=1) :
    (midpoint A (U*A*Uᴴ)).trace = A.trace := by
  rw [PlatypusFrenkelMidpoint.midpoint,Matrix.trace_smul,Matrix.trace_add,
      PlatypusUnitaryEntropy.trace_conjugation _ _ hu]
  norm_num [smul_eq_mul]
  ring

theorem relativeEntropy_unitary_pinch {U A B : Matrix ι ι ℂ} (hu : Uᴴ*U=1)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hA' : (midpoint A (U*A*Uᴴ)).PosSemidef) (hB' : (midpoint B (U*B*Uᴴ)).PosSemidef)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0)
    (hz' : ∀ i, hB'.isHermitian.eigenvalues i = 0 →
      spectralWeight (midpoint A (U*A*Uᴴ)) hB'.isHermitian i = 0) :
    PlatypusFrenkelEntropy.entropyDifference (midpoint A (U*A*Uᴴ)) (midpoint B (U*B*Uᴴ))
      hA'.isHermitian hB'.isHermitian ≤
    PlatypusFrenkelEntropy.entropyDifference A B hA.isHermitian hB.isHermitian := by
  apply relativeEntropy_postprocess hA hB hA' hB' hz hz'
  · rw [pinch_trace U A hu]
  · intro P hP
    exact ⟨midpoint P (Uᴴ*P*U), midpoint_effect hP (effect_conj hu hP),
      pinch_effect_pair U A P, pinch_effect_pair U B P⟩

#print axioms relativeEntropy_unitary_pinch
end PlatypusUnitaryPinchDPI
