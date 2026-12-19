module
public import PlatypusMidpointProfile
public import PlatypusFrenkelDPI

@[expose] public section
namespace PlatypusMidpointTail
open Matrix Set PlatypusSpectralEffects PlatypusHockeyScaling PlatypusFrenkelDPI
open PlatypusFrenkelEntropy PlatypusFrenkelMidpoint PlatypusMidpointProfile PlatypusMatrixLogWeights
open PlatypusFrenkelMeasurable PlatypusInertiaResolvent
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem pairing_midpoint (A B P : CMat ι) :
    pairing (midpoint A B) P = (pairing A P + pairing B P) / 2 := by
  rw [PlatypusFrenkelMidpoint.midpoint, pairing_real_smul]
  have h : pairing (A + B) P = pairing A P + pairing B P := by
    simp only [pairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
  rw [h]
  ring

theorem midpoint_profile_tail {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : 2 ≤ t) :
    profile hA.isHermitian (midpoint_psd hA hB).isHermitian t = 0 := by
  unfold profile
  let H := hA.isHermitian.sub (smul_hermitian (midpoint_psd hA hB).isHermitian t)
  have hmax := positiveTrace_effectValues H
  obtain ⟨P,hP,hEq⟩ := hmax.1
  change positiveTrace H = pairing (A - (t : ℂ) • midpoint A B) P at hEq
  rw [pairing_sub, pairing_real_smul, pairing_midpoint] at hEq
  apply le_antisymm
  · have ha := pairing_psd_nonneg hA hP
    have hb := pairing_psd_nonneg hB hP
    have hh : 0 ≤ (t-2) * pairing A P := mul_nonneg (by linarith) ha
    have hh' : 0 ≤ t * pairing B P := mul_nonneg (by linarith) hb
    linarith
  · exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)

theorem midpoint_corrected_integrand_tail {A B : CMat ι}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : 2 ≤ t) :
    hockeyDifference A (midpoint A B) hA.isHermitian (midpoint_psd hA hB).isHermitian t = 0 := by
  rw [corrected_integrand hA (midpoint_psd hA hB).isHermitian (by linarith)]
  have hz := midpoint_profile_tail hA hB ht
  unfold profile at hz
  rw [hz, max_eq_left (show 1-t ≤ 0 by linarith)]
  simp

#print axioms midpoint_profile_tail
#print axioms midpoint_corrected_integrand_tail
end PlatypusMidpointTail
