module
public import PlatypusProfileSlopes

@[expose] public section
namespace PlatypusSampledGrid
open Finset Set PlatypusMidpointProfile PlatypusSlopeJumps PlatypusProfileSlopes
open PlatypusInertiaResolvent PlatypusHockeyScaling PlatypusInertiaHermitian PlatypusHermitianTesting
open PlatypusTestingGridError
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def slopes (f x : ℕ → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => -1
  | i+1 => if i < n then (f (i+1)-f i)/(x (i+1)-x i) else 0

theorem profile_zero {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.IsHermitian)
    (htr : A.trace = 1) : profile hA.isHermitian hB 0 = 1 := by
  have h := positiveTrace_effectValues (hA.isHermitian.sub (smul_hermitian hB 0))
  have he : A - ((0 : ℝ) : ℂ) • B = A := by simp
  let z := profile hA.isHermitian hB 0
  change IsGreatest (effectValues (A - ((0:ℝ):ℂ) • B)) z at h
  have hw := Eq.mp (congrArg (fun M => IsGreatest (effectValues M) z) he) h
  have hz := hw.unique (positiveTrace_effectValues hA.isHermitian)
  exact hz.trans (by rw [positiveTrace_psd hA,htr]; simp)

theorem slopes_monotone {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.PosSemidef)
    (htr : B.trace = 1) (x : ℕ → ℝ) (hx : StrictMono x) (n : ℕ) :
    Monotone (slopes (fun i => profile hA hB.isHermitian (x i)) x n) := by
  apply monotone_nat_of_le_succ
  intro i
  cases i with
  | zero =>
    simp only [slopes, Nat.zero_add]
    split_ifs with h
    · apply (le_div_iff₀ (sub_pos.mpr (hx (Nat.lt_succ_self 0)))).2
      linarith [(profile_secant hA hB htr (hx.monotone (Nat.zero_le 1))).1]
    · norm_num
  | succ i =>
    simp only [slopes]
    by_cases hj : i+1 < n
    · have hi : i < n := by omega
      rw [ite_eq_left hi, ite_eq_left hj]
      exact profile_slope_order hA hB htr (hx (Nat.lt_succ_self i))
        (hx (Nat.lt_succ_self (i+1)))
    · rw [ite_eq_right hj]
      split_ifs with hi
      · exact div_nonpos_of_nonpos_of_nonneg
          (profile_secant hA hB htr (hx.monotone (Nat.le_succ i))).2
          (sub_nonneg.mpr (hx.monotone (Nat.le_succ i)))
      · exact le_rfl

/-- An actual pair of unit-trace PSD matrices admits an exact finite classical
realization of its sampled chords, with a controlled error inside each cell. -/
theorem sampled_grid {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (x : ℕ → ℝ) (hx : StrictMono x)
    (hx0 : x 0 = 0) (n : ℕ) :
    let f := profile hA.isHermitian hB.isHermitian
    ∃ P Q : ℕ → ℝ, (∀ i, 0 ≤ P i ∧ 0 ≤ Q i) ∧
      f (x n) + (∑ i ∈ range (n+1), P i) = 1 ∧
      (∑ i ∈ range (n+1), Q i) = 1 ∧ 0 ≤ f (x n) ∧
      ∀ j < n, ∀ u ∈ Icc (0:ℝ) 1,
        let t := (1-u)*x j+u*x (j+1)
        let c := f (x n) + ∑ i ∈ range (n+1), max (P i-t*Q i) 0
        c = (1-u)*f (x j)+u*f (x (j+1)) ∧
          f t ≤ c ∧ c-f t ≤ u*(1-u)*(x (j+1)-x j) := by
  dsimp only
  let f := profile hA.isHermitian hB.isHermitian
  let s := slopes (fun i => f (x i)) x n
  let g := fun i => f (x (min i n))
  have hs : Monotone s := slopes_monotone hA.isHermitian hB hb x hx n
  have h0 : s 0 = -1 := rfl
  have hsN : s (n+1) = 0 := by simp [s,slopes]
  have hg : ∀ i ≤ n, g i = f (x i) := fun i hi => by simp [g, Nat.min_eq_left hi]
  have hgN : g (n+1) = f (x n) := by simp [g]
  have hg0 : g 0 = 1 := by rw [hg _ (Nat.zero_le n),hx0]; exact profile_zero hA _ ha
  have hfN : 0 ≤ f (x n) := by
    unfold f profile positiveTrace PlatypusTestingCurve.posTrace
    exact Finset.sum_nonneg (fun _ _ => le_max_left 0 _)
  have hgN₀ : 0 ≤ g (n+1) := hgN.symm ▸ hfN
  have step : ∀ i < n+1, s (i+1)*(x (i+1)-x i)=g (i+1)-g i := by
    intro i hi
    by_cases h : i < n
    · rw [hg _ (by omega),hg _ h.le]
      simp only [s,slopes,ite_eq_left h]
      exact div_mul_cancel₀ _ (sub_pos.mpr (hx (Nat.lt_succ_self i))).ne'
    · have he : i=n := by omega
      subst i
      rw [hsN,hgN,hg _ le_rfl]
      ring
  obtain ⟨hnn,⟨_,hp⟩,hq⟩ := classical_weights s x g hs hx.monotone hx0 h0 hsN hg0 hgN₀ step
  rw [hgN] at hp
  refine ⟨p s x, q s, hnn,hp,hq,hfN,?_⟩
  intro j hj u hu
  have hc := classical_chord s x g (show j < n+1 by omega) hs hx.monotone hsN step hu.1 hu.2
  dsimp only at hc
  rw [hgN,hg _ hj.le,hg _ (by omega)] at hc
  have he := profile_chord_error_shape hA.isHermitian hB hb (hx.monotone (Nat.le_succ j)) hu
  exact ⟨hc,hc.symm ▸ he.1, hc.symm ▸ he.2⟩

#print axioms profile_zero
#print axioms slopes_monotone
#print axioms sampled_grid
end PlatypusSampledGrid
