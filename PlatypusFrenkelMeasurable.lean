module
public import PlatypusFrenkelMajorant
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section
namespace PlatypusFrenkelMeasurable
open Set Matrix MeasureTheory PlatypusSpectralEffects PlatypusInertiaDiagonal PlatypusInertiaHermitian
open PlatypusInertiaLayerCake PlatypusInertiaResolvent PlatypusFrenkelMajorant
open scoped ENNReal ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quad_real_smul (A : CMat ι) (r : ℝ) (x : ι → ℂ) :
    (quad ((r : ℂ) • A) x).re = r * (quad A x).re := by
  simp [quad_dot, Matrix.smul_mulVec, dotProduct_smul, Complex.mul_re]

noncomputable def shiftNat {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℕ :=
  Nat.card (Pos (shifted_hermitian (pencil_hermitian hA hC t) s).eigenvalues)

theorem shiftNat_le_card {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t s : ℝ) :
    shiftNat hA hC t s ≤ Fintype.card ι := by
  classical
  unfold shiftNat
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem shiftNat_t_antitone {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) (s : ℝ) :
    AntitoneOn (fun t => shiftNat hA.isHermitian hC t s) (Ioi 0) := by
  intro t ht u _ htu
  unfold shiftNat
  apply positive_card_mono
  intro x
  simp only [pencil, quad_sub, Complex.sub_re, quad_real_smul]
  have hh := mul_le_mul_of_nonneg_right (inv_anti₀ ht htu) (quad_nonneg_psd hA x)
  linarith

noncomputable def extendT {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ℕ :=
  if 0 < t then shiftNat hA hC t s else Fintype.card ι

theorem extendT_section_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (s : ℝ) : Measurable (fun t => extendT hA.isHermitian hC t s) := by
  apply Antitone.measurable
  intro t u htu
  by_cases ht : 0 < t
  · have hu := lt_of_lt_of_le ht htu
    simpa [extendT, ht, hu] using shiftNat_t_antitone hA hC s ht hu htu
  · by_cases hu : 0 < u
    · simpa [extendT, ht, hu] using shiftNat_le_card hA.isHermitian hC u s
    · simp [extendT, ht, hu]

/-- Count above a strict threshold is constant for sufficiently small increases.
This holds at a threshold eigenvalue as well: zero shifted values are excluded. -/
theorem shiftNat_right_stable {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian)
    (t s : ℝ) : ∃ r > s, ∀ q ∈ Ioo s r, shiftNat hA hC t q = shiftNat hA hC t s := by
  classical
  let e := (pencil_hermitian hA hC t).eigenvalues
  let f : Finset ι := Finset.univ.filter (fun i => s < e i)
  by_cases hf : f.Nonempty
  · let r := (f.image e).min' (hf.image e)
    have hr' : r ∈ f.image e := Finset.min'_mem _ _
    obtain ⟨i, hi, hir⟩ := Finset.mem_image.mp hr'
    have hr : s < r := hir ▸ (Finset.mem_filter.mp hi).2
    refine ⟨r, hr, fun q hq => ?_⟩
    unfold shiftNat
    simp only [shifted_inertia (pencil_hermitian hA hC t)]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun j => by
      simp only [sub_pos]
      exact ⟨fun h => hq.1.trans h, fun hs => hq.2.trans_le
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩))⟩)
  · refine ⟨s+1, by linarith, fun q hq => ?_⟩
    unfold shiftNat
    simp only [shifted_inertia (pencil_hermitian hA hC t)]
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight (fun j => by
      simp only [sub_pos]
      exact ⟨fun h => hq.1.trans h, fun hs => (hf ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩).elim⟩)

theorem shiftNat_s_antitone {A C : CMat ι} (hA : A.IsHermitian) (hC : C.IsHermitian) (t : ℝ) :
    Antitone (shiftNat hA hC t) := by
  intro s q hsq
  unfold shiftNat
  simp only [shifted_inertia (pencil_hermitian hA hC t)]
  apply Nat.card_le_card_of_injective
      (fun i : Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - q) =>
        (⟨i.val, sub_pos.mpr (hsq.trans_lt (sub_pos.mp i.prop))⟩ :
          Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - s)))
  intro x y h
  apply Subtype.ext
  exact congrArg (fun z : Pos (fun i => (pencil_hermitian hA hC t).eigenvalues i - s) => z.val) h

theorem extendT_joint_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) :
    Measurable (fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 p.2) := by
  apply measurable_of_Ici
  intro k
  have hchar : ((fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 p.2) ⁻¹' Ici k) =
      ⋃ q : ℚ, ((fun p : ℝ × ℝ => extendT hA.isHermitian hC p.1 (q : ℝ)) ⁻¹' Ici k) ∩
        (Prod.snd ⁻¹' Iio (q : ℝ)) := by
    ext p
    simp only [mem_preimage, mem_Ici, mem_iUnion, mem_inter_iff, mem_Iio]
    by_cases ht : 0 < p.1
    · simp only [extendT, ht, ite_true]
      constructor
      · intro hk
        obtain ⟨r, hr, hstable⟩ := shiftNat_right_stable hA.isHermitian hC p.1 p.2
        obtain ⟨q, hsq, hqr⟩ := exists_rat_btwn hr
        exact ⟨q, (hstable q ⟨hsq, hqr⟩).symm ▸ hk, hsq⟩
      · rintro ⟨q, hq, hsq⟩
        exact hq.trans (shiftNat_s_antitone hA.isHermitian hC p.1 hsq.le)
    · simp only [extendT, ht, ite_false]
      constructor
      · intro hk
        obtain ⟨q, hq⟩ := exists_rat_gt p.2
        exact ⟨q, hk, hq⟩
      · rintro ⟨_, hk, _⟩
        exact hk
  rw [hchar]
  exact MeasurableSet.iUnion fun q =>
    ((extendT_section_measurable hA hC q).comp measurable_fst measurableSet_Ici).inter
      (measurable_snd measurableSet_Iio)

/-- The actual Girardi common-majorant integrand is jointly measurable. -/
theorem majorant_measurable {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian) (c : ℝ) :
    Measurable (Function.uncurry (majorantDifference hA.isHermitian hC c)) := by
  classical
  let h1 := smul_hermitian (Matrix.isHermitian_one : (1 : CMat ι).IsHermitian) c
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
    (measurableSet_Ioi.preimage measurable_fst).inter
      (measurableSet_Ioi.preimage measurable_snd)
  have hcast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
  have hC' := hcast.comp (extendT_joint_measurable hA hC)
  have h1' := hcast.comp (extendT_joint_measurable hA h1)
  have hm' : Measurable (fun p : ℝ × ℝ => if 0 < p.1 ∧ 0 < p.2 then
      (extendT hA.isHermitian hC p.1 p.2 : ℝ≥0∞) -
      (extendT hA.isHermitian h1 p.1 p.2 : ℝ≥0∞) else 0) :=
    Measurable.ite hm (hC'.sub h1') measurable_const
  convert hm' using 1
  funext p
  by_cases hp : 0 < p.1 ∧ 0 < p.2
  · simp [Function.uncurry, majorantDifference, shiftedCount, extendT, shiftNat, hp]
  · simp [Function.uncurry, majorantDifference, hp]

theorem majorant_tonelli_exact {A C : CMat ι} (hA : A.PosSemidef) (hC : C.IsHermitian)
    (c : ℝ) : (∫⁻ t, ∫⁻ s, majorantDifference hA.isHermitian hC c t s) =
      ∫⁻ s, ∫⁻ t, majorantDifference hA.isHermitian hC c t s :=
  majorant_tonelli hA.isHermitian hC c (majorant_measurable hA hC c).aemeasurable

#print axioms majorant_tonelli_exact
#print axioms extendT_joint_measurable
#print axioms majorant_measurable
end PlatypusFrenkelMeasurable
