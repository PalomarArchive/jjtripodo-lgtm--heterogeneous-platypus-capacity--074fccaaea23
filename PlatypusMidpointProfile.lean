module
public import PlatypusHockeyScaling

@[expose] public section
namespace PlatypusMidpointProfile
open Matrix PlatypusFrenkelMeasurable PlatypusFrenkelMidpoint PlatypusMatrixLogWeights
open PlatypusFrenkelMajorant PlatypusInertiaResolvent PlatypusHockeyScaling PlatypusSpectralEffects PlatypusInertiaHermitian
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def profile {A B : CMat ι} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) : ℝ := positiveTrace (hA.sub (smul_hermitian hB t))

theorem midpoint_profile {A B : CMat ι} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {t : ℝ} (ht : t < 2) :
    profile hA.isHermitian (midpoint_psd hA hB).isHermitian t =
      (1 - t/2) * profile hA.isHermitian hB.isHermitian (t/(2-t)) := by
  have hh := hA.isHermitian.sub (smul_hermitian hB.isHermitian (t/(2-t)))
  have hc : 0 ≤ 1 - t/2 := by linarith
  have he : A - (t : ℂ) • PlatypusFrenkelMidpoint.midpoint A B =
      ((1-t/2 : ℝ) : ℂ) • (A - ((t/(2-t) : ℝ) : ℂ) • B) := by
    have hs : (t : ℂ) * ((1/2 : ℝ) : ℂ) = ((t/2 : ℝ) : ℂ) := by push_cast; ring
    have hh' : ((1-t/2 : ℝ) : ℂ) * ((t/(2-t) : ℝ) : ℂ) = ((t/2 : ℝ) : ℂ) := by
      exact_mod_cast (show (1-t/2) * (t/(2-t)) = t/2 by field_simp [show 2-t ≠ 0 by linarith])
    unfold PlatypusFrenkelMidpoint.midpoint
    rw [smul_smul, hs, smul_add, smul_sub, smul_smul, hh', ← sub_sub]
    have ha : A - ((t/2 : ℝ) : ℂ) • A = ((1-t/2 : ℝ) : ℂ) • A := by
      calc
        _ = (1 : ℂ) • A - ((t/2 : ℝ) : ℂ) • A := by simp
        _ = _ := by rw [← sub_smul]; push_cast; norm_num
    rw [ha]
  have hv := positiveTrace_smul hh hc
  have hL := positiveTrace_effectValues (hA.isHermitian.sub
    (smul_hermitian (midpoint_psd hA hB).isHermitian t))
  have hR := positiveTrace_effectValues (smul_hermitian hh (1-t/2))
  have hR' := Eq.mp (congrArg (fun H => IsGreatest (effectValues H) _) he.symm) hR
  exact (hL.unique hR').trans hv

#print axioms midpoint_profile
end PlatypusMidpointProfile
