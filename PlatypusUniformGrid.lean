module
public import PlatypusMatrixDeficiency

@[expose] public section
namespace PlatypusUniformGrid
open Set Finset PlatypusSampledGrid PlatypusMidpointProfile
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def knot (m i : ℕ) : ℝ := (i:ℝ)/((m:ℝ)+1)

theorem knot_strictMono (m : ℕ) : StrictMono (knot m) := by
  intro i j hij
  have hp : 0 < (m:ℝ)+1 := by positivity
  exact (div_lt_div_iff_of_pos_right hp).2 (by exact_mod_cast hij)

/-- A single sequence of uniform finite grids expands to cover every fixed
threshold, with mesh shrinking at rate 1/(m+1). -/
theorem uniform_grid_error {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) (m : ℕ) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := (m+1)*(m+1)
    ∃ P Q : ℕ → ℝ, (∀ i, 0 ≤ P i ∧ 0 ≤ Q i) ∧
      f (knot m n) + (∑ i ∈ range (n+1), P i) = 1 ∧
      (∑ i ∈ range (n+1), Q i) = 1 ∧ 0 ≤ f (knot m n) ∧
      ∀ t ∈ Icc (0:ℝ) (m:ℝ),
        let c := f (knot m n) + ∑ i ∈ range (n+1), max (P i-t*Q i) 0
        f t ≤ c ∧ c-f t ≤ 1/(4*((m:ℝ)+1)) := by
  dsimp only
  let n := (m+1)*(m+1)
  let f := profile hA.isHermitian hB.isHermitian
  let d : ℝ := (m:ℝ)+1
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨P,Q,hn,hp,hq,hfN,hcell⟩ :=
    sampled_grid hA hB ha hb (knot m) (knot_strictMono m) (by simp [knot]) n
  refine ⟨P,Q,hn,hp,hq,hfN,?_⟩
  intro t ht
  let j := ⌊t*d⌋₊
  have hl := Nat.floor_le (mul_nonneg ht.1 hd.le)
  have hr := Nat.lt_floor_add_one (t*d)
  change (j:ℝ) ≤ t*d at hl
  change t*d < (j:ℝ)+1 at hr
  have hnn : (n:ℝ)=d*d := by push_cast [n,d]; rfl
  have hjR : (j:ℝ) < n := by
    rw [hnn]
    apply hl.trans_lt
    apply mul_lt_mul_of_pos_right _ hd
    dsimp [d]
    linarith [ht.2]
  have hj : j < n := by exact_mod_cast hjR
  let u := t*d-(j:ℝ)
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  have hL : knot m j=(j:ℝ)/d := rfl
  have hR : knot m (j+1)=((j:ℝ)+1)/d := by simp [knot,d,Nat.cast_add]
  have hx : (1-u)*knot m j+u*knot m (j+1)=t := by
    rw [hL,hR]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    have hnumer : (1-u)*(j:ℝ)+u*((j:ℝ)+1)=t*d := by
      dsimp only [u]
      ring
    rw [hnumer, mul_div_cancel_right₀ _ hd.ne']
  have hwidth : knot m (j+1)-knot m j=1/d := by
    rw [hL,hR,← sub_div]
    ring_nf
  have he := hcell j hj u hu
  dsimp only at he
  rw [hx,hwidth] at he
  refine ⟨he.2.1,he.2.2.trans ?_⟩
  have hu4 : u*(1-u) ≤ 1/4 := by nlinarith [sq_nonneg (u-1/2)]
  calc
    _ ≤ (1/4)*(1/d) := mul_le_mul_of_nonneg_right hu4 (one_div_nonneg.mpr hd.le)
    _ = _ := by change (1/4:ℝ)*(1/d) = 1/(4*d); rw [div_mul_div_comm, one_mul]

/-- The classical hockey sticks converge pointwise on the entire half-line
along one common sequence of finite, normalized probability pairs. -/
theorem uniform_grid_converges {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : A.trace = 1) (hb : B.trace = 1) :
    let f := profile hA.isHermitian hB.isHermitian
    let n := fun m : ℕ => (m+1)*(m+1)
    ∃ P Q : ℕ → ℕ → ℝ,
      (∀ m i, 0 ≤ P m i ∧ 0 ≤ Q m i) ∧
      (∀ m, f (knot m (n m)) + (∑ i ∈ range (n m+1), P m i) = 1) ∧
      (∀ m, (∑ i ∈ range (n m+1), Q m i) = 1) ∧
      (∀ m, 0 ≤ f (knot m (n m))) ∧
      (∀ t ≥ 0, Filter.Tendsto
        (fun m => f (knot m (n m)) + ∑ i ∈ range (n m+1), max (P m i-t*Q m i) 0)
        Filter.atTop (nhds (f t))) := by
  dsimp only
  have hex := fun m => uniform_grid_error hA hB ha hb m
  dsimp only at hex
  choose P Q h using hex
  refine ⟨P,Q,fun m => (h m).1,fun m => (h m).2.1,fun m => (h m).2.2.1,
    fun m => (h m).2.2.2.1,?_⟩
  intro t ht
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (max t (1/(4*ε)))
  refine ⟨N,?_⟩
  intro m hm
  have hmR : (N:ℝ) ≤ m := by exact_mod_cast hm
  have ht' : t ≤ (m:ℝ) := (le_max_left _ _).trans ((le_of_lt hN).trans hmR)
  obtain ⟨hle,herr⟩ := (h m).2.2.2.2 t ⟨ht,ht'⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hle)]
  apply herr.trans_lt
  have hc : (1/(4*ε):ℝ) < (m:ℝ)+1 := by
    have h' := (le_max_right t (1/(4*ε))).trans_lt (hN.trans_le hmR)
    linarith
  have hc' := (div_lt_iff₀ (by positivity : 0 < 4*ε)).1 hc
  apply (div_lt_iff₀ (by positivity : 0 < 4*((m:ℝ)+1))).2
  linarith

#print axioms uniform_grid_error
#print axioms uniform_grid_converges
end PlatypusUniformGrid
