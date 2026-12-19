module

public import PlatypusFiniteTrimTV
public import PhysicalBiasedOperationalCodeAPI

@[expose] public section

open Finset Matrix
namespace PlatypusPhysicalTrimAdapter
open PlatypusBalancedBins PlatypusFiniteTrimTV HeterogeneousPlatypus HeterogeneousPlatypus.OperationalConverse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M K t : ℕ}

/-- Bool false represents physical input zero; the Finset records its positions. -/
def zeroWord (X : Finset ι) (i : ι) : Bool := !(decide (i ∈ X))

/-- Bool true represents a mark. -/
def markWord (z : Finset ι) (i : ι) : Bool := decide (i ∈ z)

omit [Fintype ι] in
theorem zeroWord_injective : Function.Injective (zeroWord (ι := ι)) := by
  intro X Y h
  ext i
  have H := congrFun h i
  unfold zeroWord at H
  by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp_all

noncomputable def marksEquiv : ↥(Finset.univ : Finset ι).powerset ≃ (ι → Bool) :=
  Equiv.ofBijective (fun z => markWord z.val) (by
    constructor
    · intro z z' h
      apply Subtype.ext
      ext i
      have hi := congrFun h i
      unfold markWord at hi
      simpa using hi
    · intro z
      refine ⟨⟨Finset.univ.filter (fun i => z i = true), Finset.mem_powerset.mpr (subset_univ _)⟩,?_⟩
      funext i
      cases hi : z i <;> simp [markWord,hi])

theorem goodWeight_matches_mark (p : ℝ) (X z : Finset ι) (hXt : X.card = t) :
    goodTensorWeight (fun _ => p) (zeroWord X) (markWord z) =
      markLikelihood p t z X := by
  classical
  by_cases hh : z ⊆ X
  · rw [markLikelihood, ite_eq_left hh]
    unfold goodTensorWeight
    have he (i : ι) : goodWeight p (zeroWord X i) (markWord z i) =
      (if i ∈ X \ z then p else 1) * (if i ∈ z then 1-p else 1) := by
      by_cases hz : i ∈ z
      · have hx := hh hz
        simp [goodWeight,zeroWord,markWord,hz,hx]
      · by_cases hx : i ∈ X <;> simp [goodWeight,zeroWord,markWord,hz,hx]
    simp_rw [he]
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter]
    have hz : Finset.univ.filter (fun i => i ∈ z) = z := by ext i; simp
    have hx : Finset.univ.filter (fun i => i ∈ X \ z) = X \ z := by ext i; simp
    rw [hx,hz,Finset.prod_const,Finset.prod_const,Finset.card_sdiff_of_subset hh,hXt]
  · rw [markLikelihood, ite_eq_right hh]
    change ¬ (∀ i, i ∈ z → i ∈ X) at hh
    push Not at hh
    obtain ⟨i,hiz,hiX⟩ := hh
    apply goodTensorWeight_zero_offSupport
    intro hh
    have hi := hh i
    simp [goodSupport,zeroWord,markWord,hiz,hiX] at hi

def inputEmbedding (E : Fin M × Fin K ↪ Finset ι) : Fin M × Fin K ↪ (ι → Bool) :=
  E.trans ⟨zeroWord,zeroWord_injective⟩

noncomputable def binIndex (j0 : Fin M) (E : Fin M × Fin K ↪ Finset ι)
    (s : Equiv.Perm (Fin M × Fin K)) (u : ι → Bool) : Fin M :=
  if h : ∃ x, inputEmbedding E x = u then (s (Classical.choose h)).1 else j0

noncomputable def binAmp (E : Fin M × Fin K ↪ Finset ι) (u : ι → Bool) : ℝ :=
  if ∃ x, inputEmbedding E x = u then 1 / Real.sqrt K else 0

theorem binIndex_at (j0 : Fin M) (E : Fin M × Fin K ↪ Finset ι)
    (s : Equiv.Perm (Fin M × Fin K)) (x : Fin M × Fin K) :
    binIndex j0 E s (inputEmbedding E x) = (s x).1 := by
  unfold binIndex
  split
  · rename_i hs
    rw [inputEmbedding E |>.injective (Classical.choose_spec hs)]
  · rename_i hn
    exact absurd ⟨x,rfl⟩ hn

theorem binAmp_sq_at (E : Fin M × Fin K ↪ Finset ι) (x : Fin M × Fin K) :
    (binAmp E (inputEmbedding E x))^2 = 1/(K:ℝ) := by
  have h : ∃ z, inputEmbedding E z = inputEmbedding E x := ⟨x,rfl⟩
  simp only [binAmp,h,ite_true,div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg K)]

theorem sum_by_retained (E : Fin M × Fin K ↪ Finset ι) (f : (ι → Bool) → ℝ)
    (hf : ∀ u, (¬ ∃ x, inputEmbedding E x = u) → f u = 0) :
    ∑ u, f u = ∑ x, f (inputEmbedding E x) := by
  rw [← Finset.sum_map Finset.univ (inputEmbedding E) f]
  symm
  exact Finset.sum_subset (subset_univ _) (fun u _ hn => hf u (fun ⟨x,hx⟩ =>
    hn (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,hx⟩)))

theorem bin_normalization (hK : 0 < K) (j0 : Fin M)
    (E : Fin M × Fin K ↪ Finset ι) (s : Equiv.Perm (Fin M × Fin K)) (j : Fin M) :
    (∑ u, if binIndex j0 E s u = j then (binAmp E u)^2 else 0) = 1 := by
  rw [sum_by_retained E (hf := fun u hn => by simp [binAmp,hn])]
  simp only [binIndex_at,binAmp_sq_at]
  rw [s.bijective.sum_comp (fun x : Fin M × Fin K => if x.1 = j then (1:ℝ)/K else 0)]
  rw [Fintype.sum_prod_type]
  classical
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (show (K : ℝ) ≠ 0 by exact_mod_cast hK.ne')
  · intro b _ hb
    simp [hb]
  · simp

#print axioms goodWeight_matches_mark
#print axioms bin_normalization

theorem bin_likelihood_eq (j0 : Fin M)
    (p : ℝ) (E : Fin M × Fin K ↪ Finset ι)
    (hE : ∀ x, E x ∈ (Finset.univ : Finset ι).powersetCard t)
    (s : Equiv.Perm (Fin M × Fin K)) (j : Fin M) (z : ↥(Finset.univ : Finset ι).powerset) :
    markedBinLikelihood (fun _ => p) (binIndex j0 E s) (binAmp E) j (marksEquiv z) / (M : ℝ) =
     pushHash (fun x => (s x).1) (fun x => retainedWeight (t := t) p E x z) j := by
  classical
  unfold markedBinLikelihood
  rw [sum_by_retained E (hf := fun u hn => by simp [binAmp,hn])]
  simp only [binIndex_at, binAmp_sq_at]
  simp only [inputEmbedding,Function.Embedding.trans_apply,
    Function.Embedding.coeFn_mk]
  have he (x : Fin M × Fin K) : (E x).card = t := (Finset.mem_powersetCard.mp (hE x)).2
  have hz : marksEquiv z = markWord z.val := rfl
  simp_rw [hz, goodWeight_matches_mark p _ _ (he _)]
  unfold pushHash
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (s x).1=j
  · simp only [hx,ite_true,retainedWeight,Nat.cast_mul]
    rw [div_eq_mul_inv, mul_inv]
    ring
  · simp [hx]

theorem bin_marginal_eq (j0 : Fin M)
    (p : ℝ) (E : Fin M × Fin K ↪ Finset ι)
    (hE : ∀ x, E x ∈ (Finset.univ : Finset ι).powersetCard t)
    (s : Equiv.Perm (Fin M × Fin K)) (z : ↥(Finset.univ : Finset ι).powerset) :
    markedOutputMass (markedBinLikelihood (fun _ => p) (binIndex j0 E s) (binAmp E)) (marksEquiv z) =
      ∑ x, retainedWeight (t := t) p E x z := by
  unfold markedOutputMass
  simp only [Fintype.card_fin, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv, bin_likelihood_eq j0 p E hE s]
  exact pushHash_sum _ _

theorem jointError_eq_physical (j0 : Fin M)
    (p : ℝ) (E : Fin M × Fin K ↪ Finset ι)
    (hE : ∀ x, E x ∈ (Finset.univ : Finset ι).powersetCard t)
    (s : Equiv.Perm (Fin M × Fin K)) :
    (∑ a : Fin M × (ι → Bool), |markedBinLikelihood (fun _ => p) (binIndex j0 E s)
      (binAmp E) a.1 a.2 / (M : ℝ) -
      markedOutputMass (markedBinLikelihood (fun _ => p) (binIndex j0 E s) (binAmp E)) a.2 / (M : ℝ)|) =
      jointError (fun x => (s x).1) (retainedWeight (U := Finset.univ) (t := t) p E) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  conv_lhs => rw [← marksEquiv.bijective.sum_comp]
  simp only [bin_likelihood_eq j0 p E hE s,
    bin_marginal_eq j0 p E hE s, jointError]

#print axioms bin_likelihood_eq
#print axioms jointError_eq_physical

/-- An explicit finite-block transmission witness for the native heterogeneous
platypus Stinespring channel at constant parameter p. It uses actual isometric
encoding and decoding matrices, not an assumed fidelity or code interface. -/
theorem exists_physical_floored_Z_block (p a L δ : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : 0 < a) (hL : 0 < L) (hδ : δ ≤ 1)
    (hM : 0 < M) (hMD : M ≤ (Fintype.card ι).choose t)
    (hsize : ∀ z : ↥(Finset.univ : Finset ι).powerset,
        |(z.val.card : ℝ)-(t:ℝ)*(1-p)| < a →
      z.val.card ≤ t ∧ L ≤ (Nat.choose (Fintype.card ι-z.val.card) (t-z.val.card) : ℝ))
    (hδBound :
      (((Fintype.card ι).choose t : ℕ) : ℝ) /
        ((M * ((Fintype.card ι).choose t / M) : ℕ) : ℝ) * (Real.sqrt ((M:ℝ)/L)/2) +
        (t:ℝ)*(1-p)*p/a^2 ≤ δ) :
    ∃ (A : Unit → Matrix (ι → PlatypusChannel.A) (Fin M) ℂ)
      (D : ((ι → Bool) ⊕ (ι → PlatypusChannel.B)) → Matrix (Fin M) (ι → PlatypusChannel.B) ℂ),
      (∑ a, (A a)ᴴ * A a)=1 ∧ (∑ a, (D a)ᴴ * D a)=1 ∧
      (1-δ)^2 ≤ physicalBellCodeFidelity (fun _ => p) A D := by
  classical
  let j0 : Fin M := ⟨0,hM⟩
  let : Nonempty (Fin M) := ⟨j0⟩
  let K := (Fintype.card ι).choose t / M
  have hK : 0 < K := Nat.div_pos hMD hM
  obtain ⟨E,s,hE,hTV⟩ := exists_floored_Z_partition (U := (Finset.univ : Finset ι))
    p a L hp hp' ha hL hM (by simpa using hMD) (by simpa using hsize)
  simp only [Finset.card_univ] at hTV
  change _ / 2 ≤ _ at hTV
  have ht : jointError (fun x => (s x).1) (retainedWeight (U := (Finset.univ : Finset ι))
      (t := t) p E) ≤ 2*δ := by
    have hh := hTV.trans hδBound
    exact (mul_comm δ 2) ▸ (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp hh
  refine physicalBins_completeKraus j0 (fun _ => p) (fun _ => hp) (fun _ => hp')
    (binIndex j0 E s) (binAmp E) (bin_normalization hK j0 E s) hδ ?_
  simp only [Fintype.card_fin]
  rw [jointError_eq_physical j0 p E hE s]
  exact ht

#print axioms exists_physical_floored_Z_block
end PlatypusPhysicalTrimAdapter
