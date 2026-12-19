module
public import PlatypusSlopeJumps

@[expose] public section
namespace PlatypusProfileSlopes
open Set PlatypusMidpointProfile PlatypusTestingGridError
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem profile_secant {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {a b : ℝ} (hab : a ≤ b) :
    let h := profile hA hB.isHermitian
    ((-(b-a)) ≤ h b - h a ∧ h b - h a ≤ 0) := by
  dsimp only
  have hz := PlatypusSpectralMeasure.density_curve_secant hB hA.neg htr (neg_le_neg hab)
  simp only [curve_eq_reverse_profile hA hB.isHermitian, neg_neg] at hz
  constructor <;> linarith [hz.1,hz.2]

theorem profile_slope_order {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    let h := profile hA hB.isHermitian
    (h b-h a)/(b-a) ≤ (h c-h b)/(c-b) := by
  dsimp only
  have hac := hab.trans hbc
  let u := (b-a)/(c-a)
  have hcb : c-a ≠ 0 := (sub_pos.mpr hac).ne'
  have huc : u*(c-a)=b-a := div_mul_cancel₀ _ hcb
  have hu : u ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hac.le)
    · apply (div_le_iff₀ (sub_pos.mpr hac)).2
      linarith
  have hx : (1-u)*a+u*c=b := by
    calc
      _ = a+u*(c-a) := by ring
      _ = _ := by rw [huc]; ring
  have hv : (1-u)*(c-a)=c-b := by linarith
  obtain ⟨hle,_⟩ := profile_chord_error hA hB htr hac.le hu
  rw [hx] at hle
  apply (div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)).2
  have hl := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hac.le)
  have he : ((1-u)*profile hA hB.isHermitian a+u*profile hA hB.isHermitian c)*(c-a) =
      (c-b)*profile hA hB.isHermitian a+(b-a)*profile hA hB.isHermitian c := by
    rw [add_mul, mul_right_comm (1-u), mul_right_comm u, hv, huc]
  rw [he] at hl
  nlinarith

#print axioms profile_secant
#print axioms profile_slope_order
end PlatypusProfileSlopes
