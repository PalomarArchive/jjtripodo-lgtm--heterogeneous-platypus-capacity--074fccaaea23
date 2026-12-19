module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PhysicalBiasedOperationalCodeAPI

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset Filter PlatypusChannel OperationalConverse
open scoped Topology

/-- There is a finite-dimensional physical CPTP code with the specified rate
and squared Bell fidelity at the indicated blocklength. Arbitrary (finite)
encoder and decoder Kraus families are allowed. -/
def NativePlatypusBlock (p : ℝ) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ K G J : Type, ∃ fK : Fintype K, ∃ fG : Fintype G, ∃ fJ : Fintype J,
  ∃ dK : DecidableEq K, ∃ neK : Nonempty K,
  letI := fK; letI := fG; letI := fJ; letI := dK; letI := neK
  ∃ (L : G → Matrix (Fin n → A) K ℂ) (D : J → Matrix K (Fin n → B) ℂ),
    (∑ a,(L a)ᴴ*L a)=1 ∧ (∑ a,(D a)ᴴ*D a)=1 ∧
    r ≤ Real.log (Fintype.card K : ℝ)/(n:ℝ) ∧
    1-ε ≤ physicalBellCodeFidelity (fun _ : Fin n => p) L D

theorem nativeBlock_of_code {p r ε : ℝ} {n : ℕ} {K G J : Type}
    [Fintype K] [Fintype G] [Fintype J] [DecidableEq K] [Nonempty K]
    (L : G → Matrix (Fin n → A) K ℂ) (D : J → Matrix K (Fin n → B) ℂ)
    (hL : (∑ a,(L a)ᴴ*L a)=1) (hD : (∑ a,(D a)ᴴ*D a)=1)
    (hr : r ≤ Real.log (Fintype.card K : ℝ)/(n:ℝ))
    (hF : 1-ε ≤ physicalBellCodeFidelity (fun _ : Fin n => p) L D) :
    NativePlatypusBlock p n r ε :=
  ⟨K,G,J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,L,D,hL,hD,hr,hF⟩

/-- Operationally achievable rate with error going to zero, allowing
arbitrarily small positive rate slack. Code families at each large block
length can be selected by the witnesses of the existential statement. -/
def NativePlatypusAchievable (p r : ℝ) : Prop :=
  ∃ ε : ℕ→ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ s > 0,
    ∀ᶠ n in atTop, ε n ∈ Set.Icc (0:ℝ) (1/2) ∧ NativePlatypusBlock p n (r-s) (ε n)

theorem nativePlatypusAchievable_converse {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : NativePlatypusAchievable p r) :
    r ≤ Real.log (scalarCapacityValue (max p (1-p))) := by
  obtain ⟨ε,hε,hblock⟩ := hr
  apply le_of_forall_pos_le_add
  intro s hs
  have hi : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hb : ∀ᶠ n in atTop, 0 < n ∧ ε n ∈ Set.Icc (0:ℝ) (1/2) ∧
      ∃ R : ℝ, r-s ≤ R/(n:ℝ) ∧
        (1-2*ε n)*R ≤ (n:ℝ)*Real.log (scalarCapacityValue (max p (1-p))) + Real.binEntropy (ε n) := by
    filter_upwards [eventually_gt_atTop (0:ℕ), hblock s hs] with n hn hFn
    obtain ⟨he, K,G,J,fK,fG,fJ,dK,neK,L,D,hL,hD,hrn,hF⟩ := hFn
    let fKI : Fintype K := fK; let fGI : Fintype G := fG; let fJI : Fintype J := fJ; let dKI : DecidableEq K := dK; let neKI : Nonempty K := neK
    refine ⟨hn,he,Real.log (Fintype.card K : ℝ),hrn,?_⟩
    have h := physical_all_bias_finite_weak_converse (fun _ : Fin n => p) (fun _ => hp) L hL D hD he hF
    have hnrm (i : Fin n) : normalizeBiasHet (fun _ : Fin n => p) i = max p (1-p) := by
      unfold normalizeBiasHet paramFlipHet
      by_cases H : p < 1/2
      · simp only [H,decide_true,ite_true,max_eq_right (by linarith : p ≤ 1-p)]
      · simp only [H,decide_false,Bool.false_eq_true,ite_false,max_eq_left (by linarith [le_of_not_gt H] : 1-p ≤ p)]
    simp_rw [hnrm] at h
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using h
  let C := Real.log (scalarCapacityValue (max p (1-p)))
  let prop (n : ℕ) (R : ℝ) :=
    r-s ≤ R/(n:ℝ) ∧ (1-2*ε n)*R ≤ (n:ℝ)*C + Real.binEntropy (ε n)
  classical
  let m (n : ℕ) : ℝ := if h : ∃ R, prop n R then Real.exp (Classical.choose h) else 1
  have hb' : ∀ᶠ n in atTop, 0 < n ∧ ε n ∈ Set.Icc (0:ℝ) (1/2) ∧
      r-s ≤ Real.log (m n)/(n:ℝ) ∧
      (1-2*ε n)*Real.log (m n) ≤ (n:ℝ)*C+Real.binEntropy (ε n) := by
    filter_upwards [hb] with n hn
    obtain ⟨hn,he,hR⟩ := hn
    have hv : ∃ R, prop n R := hR
    have hm : prop n (Real.log (m n)) := by
      simpa only [m,dite_eq_left hv,Real.log_exp] using Classical.choose_spec hv
    exact ⟨hn,he,hm⟩
  have hh := weak_converse_of_block_bounds hε hi hb'
  linarith only [hh]

#print axioms nativePlatypusAchievable_converse
theorem nativePlatypusAchievable_one : NativePlatypusAchievable 1 (Real.log 2) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  intro s hs
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ⟨⟨le_rfl,by norm_num⟩,?_⟩
  obtain ⟨L,D,hL,hD,hF⟩ := noiselessPlatypusOne_completeKraus (ι := Fin n)
  refine nativeBlock_of_code L D hL hD ?_ (by simpa using hF)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [(mul_div_cancel_left₀ _ hn'.ne')]
  linarith

theorem nativePlatypusAchievable_zero : NativePlatypusAchievable 0 (Real.log 2) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  intro s hs
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  refine ⟨⟨le_rfl,by norm_num⟩,?_⟩
  obtain ⟨L,D,hL,hD,hF⟩ := noiselessPlatypusOne_completeKraus (ι := Fin n)
  have hE : (L ())ᴴ * L () = 1 := by simpa using hL
  obtain ⟨L',D',hL',hD',hF'⟩ := transported_complete_code (fun _ : Fin n => 1) (fun _ => true) (L ()) D hE hD
  have hparam : paramFlipHet (fun _ : Fin n => 1) (fun _ => true) = (fun _ => 0) := by
    funext i
    norm_num [paramFlipHet]
  have hLfun : (fun _ : Unit => L ()) = L := by funext u; cases u; rfl
  rw [hparam,hLfun] at hF'
  refine nativeBlock_of_code L' D' hL' hD' ?_ (by simpa [hF'] using hF)
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [(mul_div_cancel_left₀ _ hn'.ne')]
  linarith

#print axioms nativePlatypusAchievable_one
#print axioms nativePlatypusAchievable_zero
/-- A finite direct code from normalized bias, with no loss in rate or
fidelity when rotating it back to the requested physical bias. -/
theorem nativeBlock_of_marked_normalized_code {p r δ : ℝ} {n : ℕ} {K J : Type}
    [Fintype K] [Fintype J] [DecidableEq K] [Nonempty K]
    (L : Unit → Matrix (Fin n → A) K ℂ) (D : J → Matrix K (Fin n → B) ℂ)
    (hL : (∑ a,(L a)ᴴ*L a)=1) (hD : (∑ a,(D a)ᴴ*D a)=1)
    (hr : r ≤ Real.log (Fintype.card K : ℝ)/(n:ℝ))
    (hF : (1-δ)^2 ≤ physicalBellCodeFidelity (fun _ : Fin n => max p (1-p)) L D) :
    NativePlatypusBlock p n r (2*δ) := by
  classical
  have hf0 : (L ())ᴴ*L ()=1 := by simpa using hL
  have hweak : 1-2*δ ≤ (1-δ)^2 := by nlinarith [sq_nonneg δ]
  by_cases hp : p < 1/2
  · have hp' : max p (1-p) = 1-p := max_eq_right (by linarith)
    simp only [hp'] at hF
    obtain ⟨L',D',hL',hD',hF'⟩ := transported_complete_code (fun _ : Fin n => 1-p)
      (fun _ => true) (L ()) D hf0 hD
    have hparam : paramFlipHet (fun _ : Fin n => 1-p) (fun _ => true) = (fun _ => p) := by
      funext i
      simp [paramFlipHet]
    have hLfun : (fun _ : Unit => L ()) = L := by funext u; cases u; rfl
    rw [hparam,hLfun] at hF'
    exact nativeBlock_of_code L' D' hL' hD' hr (hF'.symm ▸ hweak.trans hF)
  · have hp' : max p (1-p) = p := max_eq_left (by linarith [le_of_not_gt hp])
    simp only [hp'] at hF
    exact nativeBlock_of_code L D hL hD hr (hweak.trans hF)

/-- For an already established direct bound, the supremum is forced to be
the displayed capacity by the arbitrary-CPTP weak converse. -/
theorem nativePlatypus_capacity_of_direct {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hdir : ∀ r < Real.log (scalarCapacityValue (max p (1-p))), NativePlatypusAchievable p r) :
    sSup {r | NativePlatypusAchievable p r} = Real.log (scalarCapacityValue (max p (1-p))) := by
  let C := Real.log (scalarCapacityValue (max p (1-p)))
  have hn : ({r | NativePlatypusAchievable p r} : Set ℝ).Nonempty := ⟨C-1,hdir _ (by dsimp [C]; linarith)⟩
  have hba : BddAbove {r | NativePlatypusAchievable p r} := ⟨C,fun _ hr => nativePlatypusAchievable_converse hp hr⟩
  apply le_antisymm (csSup_le hn fun _ hr => nativePlatypusAchievable_converse hp hr)
  by_contra! hlt
  obtain ⟨r,hr,hC⟩ := exists_between hlt
  exact (not_lt_of_ge (le_csSup hba (hdir r hC))) hr

#print axioms nativeBlock_of_marked_normalized_code
#print axioms nativePlatypus_capacity_of_direct

theorem nativeBlock_mono {p r r' ε ε' : ℝ} {n : ℕ}
    (h : NativePlatypusBlock p n r ε) (hr : r' ≤ r) (he : ε ≤ ε') :
    NativePlatypusBlock p n r' ε' := by
  obtain ⟨K,G,J,fK,fG,fJ,dK,neK,L,D,hL,hD,hr0,hF⟩ := h
  exact ⟨K,G,J,fK,fG,fJ,dK,neK,L,D,hL,hD,hr.trans hr0,(sub_le_sub_left he 1).trans hF⟩

theorem nativePlatypusAchievable_zero_rate {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    NativePlatypusAchievable p 0 := by
  refine ⟨fun _ => 0,tendsto_const_nhds,?_⟩
  intro s hs
  apply Eventually.of_forall
  intro n
  refine ⟨⟨le_rfl,by norm_num⟩,?_⟩
  classical
  let P : Fin n → ℝ := fun _ => p
  let h : (Fin n→Bool) → Unit := fun _ => ()
  let g : (Fin n→Bool) → ℝ := fun x => if x=(fun _ => false) then 1 else 0
  have hn (j : Unit) : (∑ x, if h x=j then (g x)^2 else 0)=1 := by
    cases j
    simp [h,g,ite_pow]
  have hTV : (∑ a : Unit × (Fin n→Bool),
      |markedBinLikelihood P h g a.1 a.2/(Fintype.card Unit : ℝ) -
       markedOutputMass (markedBinLikelihood P h g) a.2/(Fintype.card Unit : ℝ)|) ≤ 2*(0:ℝ) := by
    simp [markedOutputMass]
  obtain ⟨L,D,hL,hD,hF⟩ := physicalBins_completeKraus () P (fun _ => hp.1) (fun _ => hp.2) h g hn
    (show (0:ℝ)≤1 by norm_num) hTV
  exact nativeBlock_of_code L D hL hD (by simpa using hs.le) (by simpa using hF)

#print axioms nativePlatypusAchievable_zero_rate

/-- Diagonalizing the ordinary independent rate and error slacks gives one
vanishing error sequence shared by every fixed positive rate slack. -/
theorem nativePlatypusAchievable_iff_double_slack {p r : ℝ} :
    NativePlatypusAchievable p r ↔
      ∀ s > 0, ∀ e > 0, ∀ᶠ n in atTop, NativePlatypusBlock p n (r-s) e := by
  classical
  constructor
  · intro h s hs e he
    obtain ⟨ε,hε,hb⟩ := h
    filter_upwards [hb s hs,hε.eventually (gt_mem_nhds he)] with n hn hne
    exact nativeBlock_mono hn.2 le_rfl hne.le
  · intro h
    let S (n : ℕ) : Set ℝ := {v | v ∈ Set.Icc (0:ℝ) (1/2) ∧ NativePlatypusBlock p n (r-v) v}
    have hb (n : ℕ) : BddBelow (S n) := ⟨0,fun _ hx => hx.1.1⟩
    have hh {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) : ∀ᶠ n in atTop, a ∈ S n := by
      filter_upwards [h a ha a ha] with n hn
      exact ⟨⟨ha.le,ha'⟩,hn⟩
    have hh0 : ∀ᶠ n in atTop, (S n).Nonempty := by
      filter_upwards [hh (a := 1/4) (by norm_num) (by norm_num)] with n hn
      exact ⟨_,hn⟩
    let ε (n : ℕ) : ℝ := sInf (S n) + ((n:ℝ)+1)⁻¹
    have hpos (n : ℕ) : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    have hη : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hε : Tendsto ε atTop (nhds 0) := by
      apply Metric.tendsto_atTop.mpr
      intro a ha
      let b := min (a/3) (1/4)
      have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
      have hb1 : b ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
      apply eventually_atTop.mp
      filter_upwards [hh hb0 hb1, hη.eventually (gt_mem_nhds (show 0<a/3 by linarith))] with n hno hne
      have hi0 : 0 ≤ sInf (S n) := le_csInf ⟨_,hno⟩ (fun _ hmem => hmem.1.1)
      have hib : sInf (S n) ≤ b := csInf_le (hb n) hno
      have hε0 : 0 ≤ ε n := by dsimp [ε]; linarith [hpos n]
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hε0]
      dsimp [ε]
      linarith [show b ≤ a/3 from min_le_left ..]
    refine ⟨ε,hε,?_⟩
    intro s hs
    have ht : 0 < min s (1/2) := lt_min hs (by norm_num)
    filter_upwards [hh0,hε.eventually (gt_mem_nhds ht)] with n hne hsmall
    have hεinf : sInf (S n) < ε n := by dsimp [ε]; linarith [hpos n]
    obtain ⟨u,hu,huε⟩ := exists_lt_of_csInf_lt hne hεinf
    have hεs : ε n ≤ s := hsmall.le.trans (min_le_left ..)
    have hε1 : ε n ≤ 1/2 := hsmall.le.trans (min_le_right ..)
    refine ⟨⟨hu.1.1.trans huε.le,hε1⟩,nativeBlock_mono hu.2 ?_ huε.le⟩
    linarith only [huε,hεs]

#print axioms nativePlatypusAchievable_iff_double_slack

theorem nativePlatypusAchievable_mono {p r r' : ℝ}
    (h : NativePlatypusAchievable p r) (hr : r' ≤ r) : NativePlatypusAchievable p r' := by
  rw [nativePlatypusAchievable_iff_double_slack] at h ⊢
  intro s hs e he
  filter_upwards [h s hs e he] with n hn
  exact nativeBlock_mono hn (sub_le_sub_right hr s) le_rfl

/-- Exact reduction target for the constant-composition coding argument:
a physical unit-Kraus encoder, a whole-channel decoder and real rate.
Not a synonym for operational capacity: this states finite codes built for
a narrower input family, and the reduction below proves capacity from them. -/
def NativeMarkedInteriorDirect : Prop :=
  ∀ (p t R δ : ℝ), p ∈ Set.Ico (1/2:ℝ) 1 → t ∈ Set.Ioo (0:ℝ) 1 →
    0 < R → R < coherentScalar p (1-t) → δ ∈ Set.Ioc (0:ℝ) 1 →
    ∀ᶠ n in atTop,
      ∃ (M : ℕ) (hM : 0 < M),
      letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      ∃ (L : Unit → Matrix (Fin n → A) (Fin M) ℂ)
        (D : ((Fin n→Bool) ⊕ (Fin n→B)) → Matrix (Fin M) (Fin n→B) ℂ),
        (∑ a, (L a)ᴴ*L a)=1 ∧ (∑ a,(D a)ᴴ*D a)=1 ∧
        (n:ℝ)*R ≤ Real.log (M:ℝ) ∧
        (1-δ)^2 ≤ physicalBellCodeFidelity (fun _ : Fin n => p) L D

theorem nativePlatypus_achievable_below_form_from_marked (hmark : NativeMarkedInteriorDirect)
    {p r : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hr : r < Real.log (scalarCapacityValue (max p (1-p)))) :
    NativePlatypusAchievable p r := by
  by_cases hr0 : r ≤ 0
  · exact nativePlatypusAchievable_mono (nativePlatypusAchievable_zero_rate hp) hr0
  let P := max p (1-p)
  have hP0 : (1/2:ℝ) ≤ P := by dsimp [P]; by_cases h : 1/2 ≤ p <;> linarith [le_max_left p (1-p),le_max_right p (1-p)]
  have hP1 : P ≤ 1 := max_le hp.2 (by linarith [hp.1])
  rcases eq_or_lt_of_le hP1 with hP | hP
  · change r < Real.log (scalarCapacityValue P) at hr
    rw [hP,scalarCapacityValue_at_one] at hr
    have h : p=0 ∨ p=1 := by
      by_cases hb : p ≤ 1-p
      · left
        dsimp [P] at hP
        rw [max_eq_right hb] at hP
        linarith
      · right
        dsimp [P] at hP
        rw [max_eq_left (le_of_not_ge hb)] at hP
        exact hP
    rcases h with rfl | rfl
    · exact nativePlatypusAchievable_mono nativePlatypusAchievable_zero hr.le
    · exact nativePlatypusAchievable_mono nativePlatypusAchievable_one hr.le
  · have hp0 : 0 < P := by linarith
    obtain ⟨x,hx,hC,hstat⟩ := scalarCapacityValue_attained_interior hP0 hP
    obtain ⟨hm0,hm1,_,hopt⟩ := scalar_optimum_entropy hp0 hP hx.1 hx.2 hstat
    let m := (x-P)/(1-P)
    have hm : m ∈ Set.Ioo (0:ℝ) 1 := ⟨hm0,hm1⟩
    have ht : 1-m ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hm.2],by linarith [hm.1]⟩
    have hval : coherentScalar P m = Real.log (scalarCapacityValue P) := by
      rw [← local_mass_entropy hp0 hP hm.1 hm.2, hC]
      exact hopt
    rw [nativePlatypusAchievable_iff_double_slack]
    intro s hs e he
    let δ := min (e/2) 1
    have hδ : δ ∈ Set.Ioc (0:ℝ) 1 := ⟨lt_min (by linarith) zero_lt_one,min_le_right ..⟩
    have hy : r < coherentScalar P (1-(1-m)) := by rwa [sub_sub_cancel,hval]
    filter_upwards [eventually_gt_atTop (0:ℕ),hmark P (1-m) r δ ⟨hP0,hP⟩ ht (lt_of_not_ge hr0) hy hδ] with n hn hblock
    obtain ⟨M,hM,L,D,hL,hD,hrn,hF⟩ := hblock
    let nM : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
    have hrate : r ≤ Real.log (Fintype.card (Fin M) : ℝ)/(n:ℝ) := by
      rw [Fintype.card_fin,le_div_iff₀]
      · simpa only [mul_comm] using hrn
      · exact_mod_cast hn
    apply nativeBlock_mono (nativeBlock_of_marked_normalized_code L D hL hD hrate hF) (by linarith)
    have hde : δ ≤ e/2 := min_le_left .. 
    linarith

theorem nativePlatypus_capacity_from_marked (hmark : NativeMarkedInteriorDirect)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    sSup {r | NativePlatypusAchievable p r} = Real.log (scalarCapacityValue (max p (1-p))) :=
  nativePlatypus_capacity_of_direct hp (fun _ hr => nativePlatypus_achievable_below_form_from_marked hmark hp hr)

#print axioms nativePlatypus_capacity_from_marked

end HeterogeneousPlatypus
