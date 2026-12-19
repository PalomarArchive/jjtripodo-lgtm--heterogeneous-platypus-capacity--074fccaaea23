module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators

namespace PlatypusBalancedBins

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

/-- Ordered distinct pairs, with the first coordinate given as a sigma index. -/
abbrev Pair (A : Type*) := Σ a : A, {b : A // b ≠ a}

theorem pair_card : Fintype.card (Pair A) = Fintype.card A * (Fintype.card A - 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_subtype_compl (fun b : A => b = _), Fintype.card_subtype_eq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

def select (x y : A) (h : x ≠ y) (p : Equiv.Perm A) : Pair A :=
  ⟨p x, ⟨p y, fun e => h (p.injective e).symm⟩⟩

omit [Fintype A] [DecidableEq A] in
theorem pair_ext (q r : Pair A) (h1 : q.1 = r.1) (h2 : q.2.val = r.2.val) : q = r := by
  rcases q with ⟨a, b⟩
  rcases r with ⟨c, d⟩
  change a = c at h1
  subst c
  exact congrArg (Sigma.mk a) (Subtype.ext h2)

omit [Fintype A] in
theorem select_surjective (x y : A) (h : x ≠ y) :
    Function.Surjective (select x y h) := by
  intro ⟨a, b, hb⟩
  let u := Equiv.swap x a
  have hu : u x = a := Equiv.swap_apply_left _ _
  have huy : u y ≠ a := fun e => h (u.injective (hu.trans e.symm))
  let v := Equiv.swap (u y) b
  have hv : v a = a := Equiv.swap_apply_of_ne_of_ne (Ne.symm huy) (Ne.symm hb)
  refine ⟨u.trans v, ?_⟩
  have hl : v (u x) = a := (congrArg v hu).trans hv
  have hr : v (u y) = b := Equiv.swap_apply_left _ _
  exact pair_ext _ _ hl hr

theorem fiber_card (x y : A) (h : x ≠ y) (a b : Pair A) :
    Fintype.card {p : Equiv.Perm A // select x y h p = a} =
      Fintype.card {p : Equiv.Perm A // select x y h p = b} := by
  obtain ⟨v, hv⟩ := select_surjective a.1 a.2.val (Ne.symm a.2.property) b
  have hv1 : v a.1 = b.1 := congrArg Sigma.fst hv
  have hv2 : v a.2.val = b.2.val := congrArg (fun q : Pair A => q.2.val) hv
  let e : Equiv.Perm (Equiv.Perm A) :=
    ⟨fun p => p.trans v, fun p => p.trans v.symm,
     fun p => by ext z; simp, fun p => by ext z; simp⟩
  refine Fintype.card_congr (Equiv.subtypeEquiv e (fun p => ?_))
  constructor
  · intro hp
    have hp1 : p x = a.1 := congrArg Sigma.fst hp
    have hp2 : p y = a.2.val := congrArg (fun q : Pair A => q.2.val) hp
    have h1 : v (p x) = b.1 := (congrArg v hp1).trans hv1
    have h2 : v (p y) = b.2.val := (congrArg v hp2).trans hv2
    exact pair_ext _ _ h1 h2
  · intro hp
    have hp1 : v (p x) = b.1 := congrArg Sigma.fst hp
    have hp2 : v (p y) = b.2.val := congrArg (fun q : Pair A => q.2.val) hp
    have h1 : p x = a.1 := v.injective (hp1.trans hv1.symm)
    have h2 : p y = a.2.val := v.injective (hp2.trans hv2.symm)
    exact pair_ext _ _ h1 h2


/-- Number of permutations sending the chosen pair into any specified class of target
pairs, computed by summing the equal finite fibers. -/
theorem count_class (x y : A) (h : x ≠ y) (s : Pair A → Prop) [DecidablePred s] :
    Fintype.card {p : Equiv.Perm A // s (select x y h p)} =
      Fintype.card {a : Pair A // s a} *
        Fintype.card {p : Equiv.Perm A // select x y h p = select x y h (Equiv.refl A)} := by
  let f : {p : Equiv.Perm A // s (select x y h p)} → {a : Pair A // s a} :=
    fun p => ⟨select x y h p.val, p.property⟩
  have equivFiber (a : {a : Pair A // s a}) :
      {p // f p = a} ≃ {p : Equiv.Perm A // select x y h p = a.val} := {
    toFun := fun p => ⟨p.val.val, congrArg Subtype.val p.property⟩
    invFun := fun p => ⟨⟨p.val, p.property.symm ▸ a.property⟩, Subtype.ext p.property⟩
    left_inv := fun p => rfl
    right_inv := fun p => rfl }
  calc
    _ = Fintype.card (Σ a, {p // f p = a}) :=
        Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
    _ = _ := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_congr (equivFiber _), fiber_card x y h _ (select x y h (Equiv.refl A)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

/-- Uniform probability of a class of ordered images under a uniform permutation. -/
theorem probability_class (x y : A) (h : x ≠ y) (s : Pair A → Prop) [DecidablePred s] :
    (Fintype.card {p : Equiv.Perm A // s (select x y h p)} : ℝ) /
      Fintype.card (Equiv.Perm A) =
        (Fintype.card {a : Pair A // s a} : ℝ) / Fintype.card (Pair A) := by
  have H := count_class x y h (fun _ => True)
  let e (B : Type u) : {b : B // True} ≃ B :=
    ⟨Subtype.val, fun b => ⟨b, trivial⟩, fun b => rfl, fun b => rfl⟩
  rw [Fintype.card_congr (e (Equiv.Perm A)), Fintype.card_congr (e (Pair A))] at H
  rw [count_class x y h s, H, Nat.cast_mul, Nat.cast_mul]
  have hc : (Fintype.card {p : Equiv.Perm A // select x y h p = select x y h (Equiv.refl A)} : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card {p : Equiv.Perm A // select x y h p = select x y h (Equiv.refl A)} ≠ 0 from
      (Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl A, rfl⟩⟩).ne')
  exact mul_div_mul_right _ _ hc

variable (M K : ℕ)

/-- Equal first coordinates are equivalent to a bin and an ordered distinct slot pair. -/
def sameBinPairEquiv :
    {q : Pair (Fin M × Fin K) // q.1.1 = q.2.val.1} ≃ Fin M × Pair (Fin K) := {
  toFun := fun ⟨⟨⟨i,a⟩,⟨⟨j,b⟩,hne⟩⟩,heq⟩ =>
    ⟨i, a, b, fun h => hne (Prod.ext heq.symm h)⟩
  invFun := fun ⟨i,a,b,h⟩ => ⟨⟨(i,a),(i,b),fun e => h (congrArg Prod.snd e)⟩,rfl⟩
  left_inv := fun ⟨⟨⟨i,a⟩,⟨⟨j,b⟩,hne⟩⟩,heq⟩ => by
    change i = j at heq
    subst j
    rfl
  right_inv := fun q => rfl }


theorem collision_probability_exact {M K : ℕ} (hM : 0 < M)
    (x y : Fin M × Fin K) (h : x ≠ y) :
    (Fintype.card {p : Equiv.Perm (Fin M × Fin K) // (p x).1 = (p y).1} : ℝ) /
      Fintype.card (Equiv.Perm (Fin M × Fin K)) =
        ((K - 1 : ℕ) : ℝ) / ((M * K - 1 : ℕ) : ℝ) := by
  let s : Pair (Fin M × Fin K) → Prop := fun q => q.1.1 = q.2.val.1
  change (Fintype.card {p : Equiv.Perm (Fin M × Fin K) // s (select x y h p)} : ℝ) / _ = _
  rw [probability_class x y h s, Fintype.card_congr (sameBinPairEquiv M K),
    Fintype.card_prod, pair_card, pair_card, Fintype.card_prod]
  simp only [Fintype.card_fin, Nat.cast_mul]
  rw [← mul_assoc]
  exact mul_div_mul_left _ _ (mul_ne_zero
    (show (M : ℝ) ≠ 0 by exact_mod_cast hM.ne')
    (show (K : ℝ) ≠ 0 by
      exact_mod_cast (Nat.zero_lt_of_lt x.2.isLt).ne'))

theorem collision_probability_bound {M K : ℕ} (hM : 0 < M)
    (x y : Fin M × Fin K) (h : x ≠ y) :
    (Fintype.card {p : Equiv.Perm (Fin M × Fin K) // (p x).1 = (p y).1} : ℝ) /
      Fintype.card (Equiv.Perm (Fin M × Fin K)) ≤ 1 / (M : ℝ) := by
  rw [collision_probability_exact hM x y h]
  let : Nontrivial (Fin M × Fin K) := ⟨x, y, h⟩
  have hD : 1 < M * K := by
    have hh := Fintype.one_lt_card (α := Fin M × Fin K)
    simpa [Fintype.card_prod] using hh
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hd : (0 : ℝ) < ((M * K - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hD
  apply (div_le_div_iff₀ hd hm).mpr
  rw [one_mul]
  exact_mod_cast (show (K - 1) * M ≤ M * K - 1 by
    rw [mul_comm, Nat.mul_sub_left_distrib, mul_one]
    exact Nat.sub_le_sub_left (by omega) _)

#print axioms probability_class
#print axioms collision_probability_exact
#print axioms collision_probability_bound


section TypeClass
variable {ι : Type*} [DecidableEq ι]

/-- Words are represented by their zero positions. Only subsets of those positions
can be marked. The type is held fixed, so every word compatible with the observed
mark has exactly the same likelihood. -/
noncomputable def markLikelihood (p : ℝ) (t : ℕ) (z x : Finset ι) : ℝ :=
  if z ⊆ x then p ^ (t - z.card) * (1 - p) ^ z.card else 0

theorem posterior_support (p : ℝ) (hp : 0 < p) (hp' : p < 1) (t : ℕ)
    (z : Finset ι) (X : Finset (Finset ι)) :
    X.filter (fun x => markLikelihood p t z x ≠ 0) = X.filter (z ⊆ ·) := by
  classical
  ext x
  simp only [Finset.mem_filter, markLikelihood]
  by_cases hz : z ⊆ x
  · simp [hz, (pow_pos hp (t - z.card)).ne', (pow_pos (sub_pos.mpr hp') z.card).ne']
  · simp [hz]

theorem untrimmed_posterior_support_card (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (t : ℕ) (z U : Finset ι) (hzu : z ⊆ U) (hzt : z.card ≤ t) :
    ((U.powersetCard t).filter (fun x => markLikelihood p t z x ≠ 0)).card =
      Nat.choose (U.card - z.card) (t - z.card) := by
  classical
  rw [posterior_support p hp hp']
  exact Finset.card_filter_powersetCard_subset z U t hzu hzt

/-- Conditioning a uniform input on any observed mark is uniform on its
compatible words, even after choosing a deterministic trimmed type class.
The denominator here is the trimmed support count, not the binomial count. -/
theorem posterior_uniform_on_class (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (t : ℕ) (z x : Finset ι) (X : Finset (Finset ι)) (hx : x ∈ X) (h : z ⊆ x) :
    0 < (∑ y ∈ X, markLikelihood p t z y) ∧
    markLikelihood p t z x / (∑ y ∈ X, markLikelihood p t z y) =
      (1 : ℝ) / ((X.filter (z ⊆ ·)).card : ℝ) := by
  classical
  let c := p ^ (t - z.card) * (1 - p) ^ z.card
  have hc : 0 < c := mul_pos (pow_pos hp _) (pow_pos (sub_pos.mpr hp') _)
  have sum_eq : (∑ y ∈ X, markLikelihood p t z y) = ((X.filter (z ⊆ ·)).card : ℝ) * c := by
    change (∑ y ∈ X, if z ⊆ y then c else 0) = _
    rw [← Finset.sum_filter]
    simp
  constructor
  · rw [sum_eq]
    exact mul_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx,h⟩⟩)) hc
  · rw [sum_eq]
    change (if z ⊆ x then c else 0) / _ = _
    rw [ite_eq_left h]
    simpa using (mul_div_mul_right (1 : ℝ) ((X.filter (z ⊆ ·)).card : ℝ) hc.ne')

theorem trimmed_posterior_support_card_le (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (t : ℕ) (z U : Finset ι) (hzu : z ⊆ U) (hzt : z.card ≤ t)
    (X : Finset (Finset ι)) (hX : X ⊆ U.powersetCard t) :
    (X.filter (fun x => markLikelihood p t z x ≠ 0)).card ≤
      Nat.choose (U.card - z.card) (t - z.card) := by
  classical
  rw [← untrimmed_posterior_support_card p hp hp' t z U hzu hzt]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hX)

#print axioms untrimmed_posterior_support_card
#print axioms posterior_uniform_on_class
#print axioms trimmed_posterior_support_card_le

end TypeClass
end PlatypusBalancedBins
