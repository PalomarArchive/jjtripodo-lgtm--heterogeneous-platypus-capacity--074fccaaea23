module
public import PlatypusOptimizerSpectrum
public import PlatypusBlockLogShift

@[expose] public section
namespace PlatypusSchattenEndpoint
open Set Filter Finset
open scoped Topology

variable {ι : Type*} [Fintype ι]

noncomputable def softTop (a : ι → ℝ) (r : ℝ) :=
    (∑ i, Real.exp (a i/r)) ^ r

theorem softTop_bounds (a : ι → ℝ) (i₀ : ι) (ht : ∀ i, a i ≤ a i₀)
    {r : ℝ} (hr : 0 < r) :
    Real.exp (a i₀) ≤ softTop a r ∧
      softTop a r ≤ (Fintype.card ι : ℝ)^r * Real.exp (a i₀) := by
  have he : (Real.exp (a i₀/r))^r = Real.exp (a i₀) := by
    rw [← Real.exp_mul]
    field_simp [hr.ne']
  unfold softTop
  constructor
  · rw [← he]
    apply Real.rpow_le_rpow (Real.exp_pos _).le _ hr.le
    exact Finset.single_le_sum (fun j _ => (Real.exp_pos (a j/r)).le) (Finset.mem_univ i₀)
  · have h : (∑ i, Real.exp (a i/r)) ≤ (Fintype.card ι : ℝ)*Real.exp (a i₀/r) := by
      calc
        _ ≤ ∑ _ : ι, Real.exp (a i₀/r) :=
          Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (ht i) hr.le))
        _ = _ := by simp [nsmul_eq_mul]
    calc
      _ ≤ ((Fintype.card ι : ℝ)*Real.exp (a i₀/r))^r :=
        Real.rpow_le_rpow (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) h hr.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,he]

theorem softTop_right_limit (a : ι → ℝ) (i₀ : ι) (ht : ∀ i, a i ≤ a i₀) :
    Tendsto (softTop a) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (a i₀))) := by
  let _ : Nonempty ι := ⟨i₀⟩
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcont : ContinuousAt (fun r : ℝ => (Fintype.card ι : ℝ)^r * Real.exp (a i₀)) 0 := by
    have ht : Continuous (fun r : ℝ => (Fintype.card ι : ℝ)^r) := Real.continuous_const_rpow hc.ne'
    exact (ht.mul continuous_const).continuousAt
  have hupper : Tendsto (fun r : ℝ => (Fintype.card ι : ℝ)^r * Real.exp (a i₀))
      (𝓝[>] 0) (𝓝 (Real.exp (a i₀))) := by
    have h := hcont.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    simpa only [Real.rpow_zero, one_mul] using h
  have hpos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (hpos.mono (fun _ hr => (softTop_bounds a i₀ ht hr).1))
    (hpos.mono (fun _ hr => (softTop_bounds a i₀ ht hr).2))

#print axioms softTop_right_limit
end PlatypusSchattenEndpoint
