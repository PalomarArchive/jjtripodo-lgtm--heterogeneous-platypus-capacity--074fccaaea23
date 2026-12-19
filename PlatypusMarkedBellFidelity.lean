module

public import PlatypusMarkedBinSecrecy
public import PlatypusMarkedDecoder
public import Mathlib.Analysis.Complex.Order

@[expose] public section

namespace HeterogeneousPlatypus
open Finset

variable {J Z R : Type*} [Fintype J] [Fintype Z] [Fintype R] [DecidableEq J] [DecidableEq Z] [DecidableEq R]

/-- Pure output of the marked-bin decoder, with lexical register order
reference, decoded message, decoder environment, channel environment. -/
noncomputable def decodedMarkedAmplitude (u : J → Z → ℝ)
    (a b : J) (q : Z ⊕ R) (z : Z) : ℂ :=
  if a=b ∧ q=Sum.inl z then
    ((Real.sqrt (u a z)/Real.sqrt (Fintype.card J : ℝ) : ℝ) : ℂ) else 0

/-- Squared norm after contracting the reference and decoded registers
against the normalized maximally entangled vector. -/
noncomputable def pureBellProjection
    (v : J → J → (Z ⊕ R) → Z → ℂ) : ℝ :=
  ∑ q : Z ⊕ R, ∑ z : Z,
    Complex.normSq ((∑ j, v j j q z)/(Real.sqrt (Fintype.card J : ℝ) : ℂ))

theorem decodedMarked_bellProjection (u : J → Z → ℝ) (hm : 0 < Fintype.card J) :
    pureBellProjection (decodedMarkedAmplitude u (R := R)) = binDecoderFidelity u := by
  let m : ℝ := Fintype.card J
  have hmp : 0 < m := by dsimp [m]; exact_mod_cast hm
  have hs : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmp.le
  have h (q : Z ⊕ R) (z : Z) :
      Complex.normSq ((∑ j, decodedMarkedAmplitude u j j q z)/(Real.sqrt (Fintype.card J : ℝ) : ℂ)) =
        if q = Sum.inl z then ((∑ j, Real.sqrt (u j z))/m)^2 else 0 := by
    by_cases he : q=Sum.inl z
    · simp only [decodedMarkedAmplitude,he,and_self,ite_true]
      have hcast : (((∑ j, Real.sqrt (u j z)/Real.sqrt m) : ℝ) : ℂ) =
          ∑ j, ((Real.sqrt (u j z)/Real.sqrt m : ℝ) : ℂ) := by
        exact map_sum Complex.ofRealHom (fun j => Real.sqrt (u j z)/Real.sqrt m) _
      rw [← hcast,← Complex.ofReal_div,Complex.normSq_ofReal]
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      rw [← pow_two]
      change (((∑ j, Real.sqrt (u j z))/Real.sqrt m)/Real.sqrt m)^2=_
      rw [div_div,hs,div_eq_mul_inv]
    · simp [decodedMarkedAmplitude,he]
  unfold pureBellProjection binDecoderFidelity
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (Sum.inl z)]
  · simp [m]
  · intro q _ hq
    simp [hq]
  · simp

#print axioms decodedMarked_bellProjection
section
open Matrix
variable {B : Type*} [Fintype B] [DecidableEq B]

/-- Flatten the two receiver indices of a marked isometry. -/
def markedJoint (V : Matrix B (J × Z) ℂ) : Matrix (B × Z) J ℂ :=
  fun bz j => V bz.1 (j,bz.2)

omit [Fintype J] [DecidableEq B] in
theorem markedJoint_isometry (V : Matrix B (J × Z) ℂ) (u : J → Z → ℝ)
    (hV : Vᴴ*V = diagonal (fun a => (u a.1 a.2 : ℂ)))
    (hn : ∀ j, ∑ z, u j z = 1) :
    (markedJoint V)ᴴ * markedJoint V = 1 := by
  ext j k
  change (∑ bz : B × Z, star (V bz.1 (j,bz.2)) * V bz.1 (k,bz.2)) = _
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  change (∑ z, (Vᴴ*V) (j,z) (k,z)) = _
  rw [hV]
  by_cases hjk : j=k
  · subst k
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    exact map_sum Complex.ofRealHom (fun z => u j z) _ |>.symm.trans
      (show (((∑ z, u j z) : ℝ) : ℂ) = 1 by rw [hn,Complex.ofReal_one])
  · simp [hjk]

/-- Physically compose the receiver isometry with each environment branch and
attach one half of the normalized reference Bell pair. -/
noncomputable def markedDecoderBellOutput (D : Matrix (J × (Z ⊕ B)) B ℂ)
    (V : Matrix B (J × Z) ℂ) (a b : J) (q : Z ⊕ B) (z : Z) : ℂ :=
  (D*V) (b,q) (a,z)/(Real.sqrt (Fintype.card J : ℝ) : ℂ)

theorem exists_marked_decoder_Bell_fidelity (j0 : J) (V : Matrix B (J × Z) ℂ)
    (u : J → Z → ℝ) (hu : ∀ j z, 0 ≤ u j z) (hn : ∀ j, ∑ z, u j z = 1)
    (hV : Vᴴ*V = diagonal (fun a => (u a.1 a.2 : ℂ)))
    (h0 : ∀ a : J × Z, u a.1 a.2 = 0 → ∀ b, V b a = 0)
    {δ : ℝ} (hδ : δ ≤ 1)
    (hTV : (∑ a : J × Z, |u a.1 a.2/(Fintype.card J : ℝ) -
      markedOutputMass u a.2/(Fintype.card J : ℝ)|) ≤ 2*δ) :
    (markedJoint V)ᴴ * markedJoint V = 1 ∧
    ∃ D : Matrix (J × (Z ⊕ B)) B ℂ, Dᴴ*D=1 ∧
      (1-δ)^2 ≤ pureBellProjection (markedDecoderBellOutput D V) := by
  have hj : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨j0⟩
  obtain ⟨D,hD,hs,hr⟩ := exists_product_marked_decoder j0 V (fun a => u a.1 a.2)
    (fun a => hu a.1 a.2) hV h0
  refine ⟨markedJoint_isometry V u hV hn,D,hD,?_⟩
  have he : markedDecoderBellOutput D V = decodedMarkedAmplitude u := by
    funext a b q z
    unfold markedDecoderBellOutput decodedMarkedAmplitude
    cases q with
    | inl z' =>
      rw [hs]
      by_cases hjz : (b,z') = (a,z)
      · have ha : a=b := (congrArg Prod.fst hjz).symm
        have hz : z'=z := congrArg Prod.snd hjz
        rw [ite_eq_left hjz,ite_eq_left ⟨ha,congrArg Sum.inl hz⟩,Complex.ofReal_div]
      · have hn' : ¬(a=b ∧ Sum.inl z' = (Sum.inl z : Z ⊕ B)) := by
          intro h
          exact hjz (Prod.ext h.1.symm (Sum.inl.inj h.2))
        rw [ite_eq_right hjz,ite_eq_right hn',zero_div]
    | inr r =>
      rw [hr]
      simp
  rw [he,decodedMarked_bellProjection u hj]
  exact conditionalBins_fidelity_ge_secrecy u hj hu hn hδ hTV
end

#print axioms markedJoint_isometry
#print axioms exists_marked_decoder_Bell_fidelity

end HeterogeneousPlatypus