module
public import PlatypusGeneralHockey

@[expose] public section
namespace PlatypusHockeyTriangle
open Set MeasureTheory Matrix
open PlatypusGeneralHockey PlatypusReverseProfile PlatypusSpectralEffects PlatypusMatrixLogWeights 
open PlatypusInertiaResolvent PlatypusHockeyScaling PlatypusFrenkelDPI PlatypusMidpointProfile
open PlatypusFrenkelEntropy PlatypusSymmetricEntropyIntegral
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem identity_effect : Effect (1 : Matrix ι ι ℂ) := by
  intro x
  rw [quad_identity]
  exact ⟨Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _),le_rfl⟩

theorem profile_ge_trace {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    A.trace.re-t*B.trace.re ≤ profile hA hB t := by
  have hh := (positiveTrace_effectValues (hA.sub (smul_hermitian hB t))).2
    ⟨1,identity_effect,rfl⟩
  change pairing (A-(t:ℂ) • B) 1 ≤ _ at hh
  simpa only [pairing_trace,mul_one,Matrix.trace_sub,Matrix.trace_smul,Complex.sub_re,
    smul_eq_mul,Complex.re_ofReal_mul,profile] using hh

theorem hockeyC_nonneg {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    0 ≤ hockeyC hA hB t := by
  unfold hockeyC
  split_ifs with h
  · exact sub_nonneg.mpr (profile_ge_trace hA hB t)
  · rw [sub_zero]
    exact PlatypusMatrixDeficiency.profile_nonneg hA hB t

theorem profile_triangle {A T B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hT : T.IsHermitian) (hB : B.IsHermitian) {s : ℝ} (hs : 0 ≤ s) :
    profile hA hB (s^2) ≤ profile hA hT s+s*profile hT hB s := by
  obtain ⟨P,hP,he⟩ := (positiveTrace_effectValues (hA.sub (smul_hermitian hB (s^2)))).1
  have h1 := (positiveTrace_effectValues (hA.sub (smul_hermitian hT s))).2 ⟨P,hP,rfl⟩
  have h2 := (positiveTrace_effectValues (hT.sub (smul_hermitian hB s))).2 ⟨P,hP,rfl⟩
  change profile hA hB (s^2) = pairing (A-((s^2:ℝ):ℂ) • B) P at he
  change pairing (A-(s:ℂ) • T) P ≤ profile hA hT s at h1
  change pairing (T-(s:ℂ) • B) P ≤ profile hT hB s at h2
  rw [he]
  simp only [pairing_sub,pairing_real_smul] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h2 hs]

theorem hockeyC_triangle {A T B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hT : T.IsHermitian) (hB : B.IsHermitian) {s : ℝ} (hs : 0 < s) :
    hockeyC hA hB (s^2) ≤ hockeyC hA hT s+s*hockeyC hT hB s := by
  have h := profile_triangle hA hT hB hs.le
  by_cases hh : s < 1
  · have hh' : s^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+s by positivity)]
    simp only [hockeyC,ite_eq_left hh,ite_eq_left hh']
    nlinarith
  · have hh' : ¬s^2 < 1 := by nlinarith
    simpa only [hockeyC,ite_eq_right hh,ite_eq_right hh',sub_zero] using h

noncomputable def relEntropy {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) : ℝ :=
    entropyDifference A B hA hB - A.trace.re+B.trace.re

theorem hockeyC_forward {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hz : ∀ i, hB.isHermitian.eigenvalues i = 0 → spectralWeight A hB.isHermitian i = 0) :
    IntegrableOn (fun t => hockeyC hA.isHermitian hB.isHermitian t/t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), hockeyC hA.isHermitian hB.isHermitian t/t) =
      relEntropy hA.isHermitian hB.isHermitian := hockeyC_integral hA hB hz

theorem hockeyC_backward {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hz : ∀ i, hA.isHermitian.eigenvalues i = 0 → spectralWeight B hA.isHermitian i = 0) :
    IntegrableOn (fun t => hockeyC hA.isHermitian hB.isHermitian t/t^2) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), hockeyC hA.isHermitian hB.isHermitian t/t^2) =
      relEntropy hB.isHermitian hA.isHermitian := by
  let g := fun t => hockeyC hB.isHermitian hA.isHermitian t/t
  let k := fun t => hockeyC hA.isHermitian hB.isHermitian t/t^2
  have h := hockeyC_forward hB hA hz
  have heq : (fun t : ℝ => (1/t^2)*g t⁻¹) =ᵐ[volume.restrict (Ioi (0:ℝ))] k := by
    have hne : ∀ᵐ t : ℝ ∂(volume.restrict (Ioi (0:ℝ))), t ≠ 1 :=
      (volume.restrict (Ioi (0:ℝ))).ae_ne _
    filter_upwards [ae_restrict_mem measurableSet_Ioi,hne] with t ht hn
    have ht' : 0 < t := ht
    dsimp [g,k]
    rw [hockeyC_reverse hA.isHermitian hB.isHermitian ht' hn]
    field_simp [ht'.ne']
  have hI : IntegrableOn (fun t => |-(t^2)⁻¹| • g t⁻¹) (Ioi (0:ℝ)) := by
    apply (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun t ht => (hasDerivAt_inv (ne_of_gt ht)).hasDerivWithinAt)
      (fun _ _ _ _ he => inv_injective he) g).mp
    rw [inv_image]
    exact h.1
  have ha : (fun t : ℝ => |-(t^2)⁻¹| • g t⁻¹) = fun t => (1/t^2)*g t⁻¹ := by
    funext t
    rw [abs_neg, abs_of_nonneg (by positivity),smul_eq_mul,one_div]
  rw [ha] at hI
  exact ⟨hI.congr heq, (integral_congr_ae heq).symm.trans ((inv_substitution g).symm.trans h.2)⟩

#print axioms hockeyC_triangle
#print axioms hockeyC_backward
end PlatypusHockeyTriangle
