module

public import PlatypusCodeSize
public import PlatypusPhysicalTrimAdapter
public import PlatypusTypeLimit

@[expose] public section

open Matrix Filter PlatypusTypeLimit
open scoped Topology BigOperators
namespace PlatypusPhysicalTrimRate
open HeterogeneousPlatypus HeterogeneousPlatypus.OperationalConverse

private lemma eventually_cast_gt (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < (n:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt x
  exact eventually_atTop.2 ⟨n,fun m hm => hn.trans_le (by exact_mod_cast hm)⟩

private lemma supportRate_le_entropy {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r < 1) : supportRate r (r*(1-p)) ≤ Real.binEntropy r := by
  let s := r*(1-p)
  have hs0 : 0 ≤ s := mul_nonneg hr (sub_nonneg.mpr hp')
  have hs1 : s ≤ r := mul_le_of_le_one_right hr (by linarith)
  have hsd : 0 < 1-s := by linarith
  have hx : (r-s)/(1-s) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hs1) hsd.le,(div_le_iff₀ hsd).2 (by linarith)⟩
  have H₀ := Real.strictConcave_binEntropy.concaveOn
  unfold ConcaveOn at H₀
  have H := (H₀.2) hx (show (1:ℝ) ∈ Set.Icc 0 1 by simp) hsd.le hs0
    (show (1-s)+s = 1 by ring)
  simp only [smul_eq_mul, Real.binEntropy_one, mul_zero, add_zero, mul_one] at H
  have E : (1-s)*((r-s)/(1-s))+s = r := by
    field_simp [hsd.ne']
    ring
  rwa [E] at H

private lemma scale_type_count (n t s : ℕ) (hst : s ≤ t) (htn : t < n) :
    (n:ℝ)*supportRate ((t:ℝ)/n) ((s:ℝ)/n) ≤
      Real.log (Nat.choose (n-s) (t-s) : ℝ) + Real.log ((n:ℝ)+1) := by
  have ns : s < n := hst.trans_lt htn
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs : (s:ℝ) < n := by exact_mod_cast ns
  have he : (n:ℝ)*supportRate ((t:ℝ)/n) ((s:ℝ)/n) =
      ((n-s:ℕ):ℝ)*Real.binEntropy (((t-s:ℕ):ℝ)/(↑(n-s:ℕ))) := by
    unfold supportRate
    rw [Nat.cast_sub ns.le, Nat.cast_sub hst]
    rw [show ((t:ℝ)/n-(s:ℝ)/n)/(1-(s:ℝ)/n) =
      ((t:ℝ)-s)/(n-s) by field_simp [hn.ne', (sub_pos.mpr hs).ne']]
    rw [←mul_assoc]
    congr 1
    field_simp [hn.ne']
  rw [he]
  refine (PlatypusTypeCount.binomial_type_count_entropy _ _ (by omega)).trans ?_
  apply add_le_add_right
  apply Real.log_le_log (by positivity)
  norm_cast
  omega

private lemma eventually_log_penalty (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log ((n:ℝ)+1) ≤ (n:ℝ)*c := by
  have ht : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / (n:ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 (by norm_num)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    convert h using 1
    ext n
    dsimp
    ring_nf
  filter_upwards [(tendsto_order.1 ht).2 c hc, eventually_cast_gt 0] with n h hn
  exact ((div_lt_iff₀ hn).1 h).le.trans_eq (mul_comm _ _)

private lemma overhead_bound {D M : ℕ} (hM : 0 < M) (hMD : M ≤ D) :
    (D:ℝ)/((M*(D/M):ℕ):ℝ) ≤ 2 := by
  have hk := Nat.div_pos hMD hM
  have hmk : M ≤ M*(D/M) := Nat.le_mul_of_pos_right M hk
  have hmod := Nat.mod_lt D hM
  have hD := Nat.mod_add_div D M
  have hnat : D ≤ 2*(M*(D/M)) := by omega
  have hpos : (0:ℝ) < ((M*(D/M):ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hM hk
  exact (div_le_iff₀ hpos).2 (by exact_mod_cast hnat)

#print axioms scale_type_count
#print axioms supportRate_le_entropy

private lemma eventually_support {p r R₂ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hR : R₂ < coherentScalar p (1-r)) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
      let t := ⌊(n:ℝ)*r⌋₊
      Real.exp ((n:ℝ)*R₂) ≤ (n.choose t : ℝ) ∧
      ∀ s : ℕ, |(s:ℝ)-(t:ℝ)*(1-p)| < (n:ℝ)*η →
        s ≤ t ∧ Real.exp ((n:ℝ)*R₂) ≤ (Nat.choose (n-s) (t-s) : ℝ) := by
  let C := coherentScalar p (1-r)
  let c := (C-R₂)/3
  have hc : 0 < c := by dsimp [c,C]; linarith
  have hα : r*(1-p) ≠ 1 := by nlinarith only [mul_pos hr0 hp0, hr1]
  obtain ⟨ξ,hξ,hξ'⟩ := Metric.continuousAt_iff.1
    (supportRate_continuousAt r (r*(1-p)) hα) c hc
  obtain ⟨ζ,hζ,hζ'⟩ := Metric.continuousAt_iff.1
    (Real.binEntropy_continuous.continuousAt (x := r)) c hc
  let η := min (ξ/3) (min (ζ/2) (r*p/3))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hηξ : η ≤ ξ/3 := min_le_left _ _
  have hηζ : η ≤ ζ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ r*p/3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η,hη,?_⟩
  filter_upwards [eventually_cast_gt (1/η),eventually_log_penalty c hc] with n hn hlog
  let t := ⌊(n:ℝ)*r⌋₊
  change Real.exp ((n:ℝ)*R₂) ≤ (n.choose t : ℝ) ∧ _
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < 1/η).trans hn
  have hfloor₁ : (t:ℝ) ≤ (n:ℝ)*r := Nat.floor_le (by positivity)
  have hfloor₂ : (n:ℝ)*r < (t:ℝ)+1 := Nat.lt_floor_add_one _
  have htn : t < n := by
    exact_mod_cast hfloor₁.trans_lt (mul_lt_of_lt_one_right hn0 hr1)
  have hf₁ : (t:ℝ)/n ≤ r := (div_le_iff₀ hn0).2 (by linarith)
  have hf₂ : r-(t:ℝ)/n < η := by
    have hnη : 1 < (n:ℝ)*η := by linarith [(div_lt_iff₀ hη).1 hn]
    apply (sub_lt_iff_lt_add).2
    have h : r-η < (t:ℝ)/n := (lt_div_iff₀ hn0).2 (by nlinarith)
    linarith
  have hdist : dist ((t:ℝ)/n) r < η := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hf₁)]
    linarith
  have hexp {k : ℕ} (hh : (n:ℝ)*(R₂+2*c) ≤ Real.log (k:ℝ)+Real.log ((n:ℝ)+1))
      (hk : 0 < k) : Real.exp ((n:ℝ)*R₂) ≤ (k:ℝ) := by
    have hmul : 0 ≤ (n:ℝ)*c := by positivity
    have E : (n:ℝ)*R₂ ≤ Real.log (k:ℝ) := by nlinarith
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hk)).1 E
  constructor
  · have he := hζ' (hdist.trans_le (hηζ.trans (by linarith)))
    rw [Real.dist_eq,abs_lt] at he
    have hbase := supportRate_le_entropy hp0.le hp1.le hr0.le hr1
    rw [supportRate_at_channel _ _ hp0 hp1 hr0 hr1] at hbase
    apply hexp _ (Nat.choose_pos htn.le)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hn0.le)
      (PlatypusTypeCount.binomial_type_count_entropy _ _ htn.le)
    dsimp [c,C] at *
    linarith [he.1]
  · intro s hsmall
    have hnorm : |(s:ℝ)/n-((t:ℝ)/n)*(1-p)| < η := by
      rw [show (s:ℝ)/n-((t:ℝ)/n)*(1-p) =
        ((s:ℝ)-(t:ℝ)*(1-p))/n by ring,abs_div,abs_of_pos hn0]
      exact (div_lt_iff₀ hn0).2 (by linarith)
    have hst : s ≤ t := by
      have hdet : η ≤ ((t:ℝ)/n)*p := by
        nlinarith only [hf₂,hηr, mul_pos hη hp0, mul_pos hη (sub_pos.mpr hp1),
           mul_nonneg hp0.le (show 0 ≤ η-(r-(t:ℝ)/n) by linarith)]
      have hss : (s:ℝ)/n ≤ (t:ℝ)/n := by
        rw [abs_lt] at hnorm
        nlinarith only [hnorm.2,hdet]
      exact_mod_cast (div_le_div_iff_of_pos_right hn0).1 hss
    refine ⟨hst, hexp ?_ (Nat.choose_pos (by omega))⟩
    suffices hS : R₂+2*c ≤ supportRate ((t:ℝ)/n) ((s:ℝ)/n) from
      (mul_le_mul_of_nonneg_left hS hn0.le).trans (scale_type_count n t s hst htn)
    have htri : dist ((s:ℝ)/n) (r*(1-p)) < ξ := by
      have hm : 0 ≤ 1-p := by linarith
      have hm' : 1-p ≤ 1 := by linarith
      rw [Real.dist_eq]
      calc
        |(s:ℝ)/n-r*(1-p)| ≤ |(s:ℝ)/n-((t:ℝ)/n)*(1-p)|+
            |((t:ℝ)/n-r)*(1-p)| := by
          convert abs_add_le ((s:ℝ)/n-((t:ℝ)/n)*(1-p)) (((t:ℝ)/n-r)*(1-p)) using 2; ring
        _ < η + η := by
          apply add_lt_add hnorm
          rw [abs_mul, abs_of_nonneg hm]
          exact (mul_le_of_le_one_right (abs_nonneg _) hm').trans_lt (by simpa [Real.dist_eq] using hdist)
        _ < ξ := by linarith
    have hh := hξ' (x := ((t:ℝ)/n,(s:ℝ)/n))
      (by rw [Prod.dist_eq]; exact max_lt (hdist.trans_le (hηξ.trans (by linarith))) htri)
    change dist (supportRate ((t:ℝ)/n) ((s:ℝ)/n)) (supportRate r (r*(1-p))) < c at hh
    rw [supportRate_at_channel _ _ hp0 hp1 hr0 hr1, Real.dist_eq, abs_lt] at hh
    dsimp [c,C] at *
    linarith [hh.1]

/-- Every positive rate strictly below the diagonal coherent information is
attained by complete physical block encoders and decoders, at any fixed slack. -/
theorem eventually_physical_Z_rate (p r R δ : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 0 < R)
    (hRC : R < coherentScalar p (1-r)) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (hM : 0 < M),
      letI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
      ∃ (A' : Unit → Matrix (Fin n → PlatypusChannel.A) (Fin M) ℂ)
        (D' : ((Fin n → Bool) ⊕ (Fin n → PlatypusChannel.B)) → Matrix (Fin M) (Fin n → PlatypusChannel.B) ℂ),
      (∑ a, (A' a)ᴴ * A' a) = 1 ∧ (∑ a, (D' a)ᴴ * D' a) = 1 ∧
      (n:ℝ)*R ≤ Real.log (M:ℝ) ∧
      (1-δ)^2 ≤ physicalBellCodeFidelity (fun _ : Fin n => p) A' D' := by
  classical
  let R₂ := (R+coherentScalar p (1-r))/2
  have hRR : R < R₂ := by dsimp [R₂]; linarith
  have hR₂ : R₂ < coherentScalar p (1-r) := by dsimp [R₂]; linarith
  obtain ⟨η,hη,hsupport⟩ := eventually_support hp0 hp1 hr0 hr1 hR₂
  filter_upwards [hsupport,PlatypusCodeSize.eventually_exponential_codeSize hR hRR hη hδ,
    eventually_cast_gt 0] with n hs hc hn
  let M := ⌈Real.exp ((n:ℝ)*R)⌉₊
  let t := ⌊(n:ℝ)*r⌋₊
  let L := Real.exp ((n:ℝ)*R₂)
  let a := (n:ℝ)*η
  change L ≤ (n.choose t : ℝ) ∧ _ at hs
  rcases hc with ⟨hM, hlog, hML, herr⟩
  have hMD : M ≤ n.choose t := by exact_mod_cast hML.trans hs.1
  have htn : (t:ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_right hn.le hr1.le)
  have hb : (1-p)*p ≤ 1 := (mul_le_of_le_one_right (sub_nonneg.mpr hp1.le) hp1.le).trans (by linarith)
  have hcheb : (t:ℝ)*(1-p)*p/a^2 ≤ 1/((n:ℝ)*η^2) := by
    rw [show (t:ℝ)*(1-p)*p = (t:ℝ)*((1-p)*p) by ring]
    have hnum : (t:ℝ)*((1-p)*p) ≤ (n:ℝ) :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hb).trans htn
    have E : 1/((n:ℝ)*η^2) = (n:ℝ)/a^2 := by
      dsimp [a]
      field_simp [hn.ne',hη.ne']
    rw [E]
    exact (div_le_div_iff_of_pos_right (show 0 < a^2 by dsimp [a]; positivity)).2 hnum
  have hδb : (n.choose t : ℝ)/((M*(n.choose t/M):ℕ):ℝ) * (Real.sqrt ((M:ℝ)/L)/2)
      + (t:ℝ)*(1-p)*p/a^2 ≤ δ := by
    refine (add_le_add ?_ hcheb).trans herr
    calc
      (n.choose t : ℝ)/((M*(n.choose t/M):ℕ):ℝ) * (Real.sqrt ((M:ℝ)/L)/2)
          ≤ 2*(Real.sqrt ((M:ℝ)/L)/2) :=
        mul_le_mul_of_nonneg_right (overhead_bound hM hMD) (by positivity)
      _ = _ := by ring
  let _ : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  obtain ⟨A',D',hA,hD,hB⟩ := PlatypusPhysicalTrimAdapter.exists_physical_floored_Z_block
    (ι := Fin n) (M := M) (t := t) p a L δ hp0.le hp1.le (by positivity) (Real.exp_pos _) hδ'
    hM (by simpa using hMD) (by intro z hz; simpa using hs.2 z.val.card hz)
    (by simpa using hδb)
  exact ⟨M,hM,A',D',hA,hD,hlog,hB⟩

#print axioms eventually_support
#print axioms eventually_physical_Z_rate
end PlatypusPhysicalTrimRate
