module
public import PlatypusMidpointTail

@[expose] public section
namespace PlatypusReverseProfile
open Matrix Set PlatypusSpectralEffects PlatypusFrenkelMajorant PlatypusFrenkelMeasurable
open PlatypusInertiaResolvent PlatypusFrenkelDPI PlatypusHockeyScaling PlatypusMatrixLogWeights PlatypusMidpointProfile

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quad_identity (x : ι → ℂ) :
    (quad (1 : Matrix ι ι ℂ) x).re = sqNorm x := by
  unfold quad sqNorm
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (∑ j, star (x i) * (1 : Matrix ι ι ℂ) i j * x j) =
      star (x i) * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [h]
  change ((star (x i)) * x i).re = Complex.normSq (x i)
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring


theorem effect_complement {P : Matrix ι ι ℂ} (hp : Effect P) :
    Effect (1-P) := by
  intro x
  rw [quad_sub, Complex.sub_re, quad_identity]
  exact ⟨sub_nonneg.mpr (hp x).2, sub_le_self _ (hp x).1⟩

theorem pairing_complement (H P : Matrix ι ι ℂ) :
    pairing H (1-P) = H.trace.re - pairing H P := by
  simp only [pairing_trace, mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re]

theorem inverse_profile {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A.trace = 1) (hb : B.trace = 1) {u : ℝ} (hu : 0 < u) :
    profile hB hA u = u * profile hA hB u⁻¹ + 1-u := by
  have hap : A.trace.re = 1 := by rw [ha]; norm_num
  have hbp : B.trace.re = 1 := by rw [hb]; norm_num
  have hid (P : Matrix ι ι ℂ) :
      pairing (B-(u:ℂ) • A) P =
        u * pairing (A-((u⁻¹:ℝ):ℂ) • B) (1-P) + 1-u := by
    rw [pairing_complement]
    simp only [pairing_sub, pairing_real_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
      smul_eq_mul, Complex.re_ofReal_mul, hap, hbp]
    field_simp [hu.ne']; ring
  have hl := positiveTrace_effectValues (hB.sub (smul_hermitian hA u))
  have hr := positiveTrace_effectValues (hA.sub (smul_hermitian hB u⁻¹))
  unfold profile
  rcases hl.1 with ⟨P,hP,hPE⟩
  rcases hr.1 with ⟨Q,hQ,hQE⟩
  apply le_antisymm
  · rw [hPE, hid]
    have h := mul_le_mul_of_nonneg_left (hr.2 ⟨1-P,effect_complement hP,rfl⟩) hu.le
    linarith
  · have h := hl.2 ⟨1-Q,effect_complement hQ,rfl⟩
    change pairing (B-(u:ℂ) • A) (1-Q) ≤ _ at h
    rw [hid, sub_sub_cancel, ← hQE] at h
    exact h

#print axioms inverse_profile
end PlatypusReverseProfile
