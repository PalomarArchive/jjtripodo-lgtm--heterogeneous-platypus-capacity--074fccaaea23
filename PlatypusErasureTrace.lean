module
public import PlatypusSectorInterpolation
public import PlatypusClockLimits

@[expose] public section
namespace PlatypusErasureTrace
open Matrix Finset Filter Set
open scoped Topology
open PlatypusSectorAverage PlatypusSectorThermal PlatypusSectorInterpolation
open PlatypusThermalWeight PlatypusThermalDerivative PlatypusSchattenEndpoint
open PlatypusTraceExpVariational PlatypusGibbsDensity PlatypusOptimizerSpectrum PlatypusScalarClock
open PlatypusClockLimits PlatypusClockDifferential PlatypusPartitionDifferential PlatypusMarkedSums

variable {ι : Type*} [DecidableEq ι]

theorem sectorAverage_self {S : Finset ι} (H : Matrix (Spin S) (Spin S) ℂ) :
    sectorAverage (S := S) H = H := by
  ext a b
  unfold sectorAverage
  have he (c : Spin (S \ S)) (x : Spin S) : amalgam x c = x := by
    funext i
    exact amalgam_left x c i.2 i.2
  simp_rw [he]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast ((Fintype.card_pos : 0 < Fintype.card (Spin (S \ S)))).ne'

noncomputable def maxEig {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

theorem maxEig_attained {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    ∃ i, maxEig hA = hA.eigenvalues i ∧ ∀ j, hA.eigenvalues j ≤ hA.eigenvalues i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  refine ⟨i,hi,fun j => ?_⟩
  rw [← hi]
  exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ j)

theorem thermalWeight_endpoint {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    Tendsto (thermalWeight hA) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (maxEig hA))) := by
  obtain ⟨i,hi,hh⟩ := maxEig_attained hA
  rw [hi]
  have h := softTop_right_limit hA.eigenvalues i hh
  have he : thermalWeight hA = softTop hA.eigenvalues := by
    funext r
    unfold thermalWeight softTop
    rw [scaled_exp_trace]
    rfl
  rwa [he]

theorem sector_right {S U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) :
    Tendsto (fun t => sectorWeight hH S (1-t)) (𝓝[<] (1:ℝ))
      (𝓝 (Real.exp (maxEig (sectorAverage_herm (S := S) hH)))) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
      simpa using h.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · have h : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Iio (1:ℝ) := self_mem_nhdsWithin
      exact h.mono (fun _ ht => sub_pos.mpr ht)
  exact (thermalWeight_endpoint (sectorAverage_herm hH)).comp h₁

theorem sector_zero {U S : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) :
    sectorWeight hH S 1 = (matExp (sectorAverage_herm (S := S) hH)).trace.re := by
  unfold sectorWeight thermalWeight
  rw [Real.rpow_one]
  have h := scaled_exp_trace (sectorAverage_herm (S := S) hH) 1
  rw [h]
  unfold z matExp
  rw [spectral_trace, Complex.re_sum]
  simp only [div_one, Complex.ofReal_re]

theorem erasure_sector_trace [Fintype ι]
    {H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ} (hH : H.IsHermitian) :
    (∑ S : Finset ι, (2:ℝ)^miss S * Real.exp (maxEig (sectorAverage_herm (S := S) hH))) ≤
      phi ^ Fintype.card ι * (matExp hH).trace.re := by
  let a := Real.log phi
  have ha : 0 < a := Real.log_pos phi_gt_one
  let T (S : Finset ι) (t : ℝ) := sectorWeight hH S (1-t)
  let F := partition (W a) T
  let n := Fintype.card ι
  let N (t : ℝ) := F t / D a t ^ n
  let RHS := (matExp hH).trace.re
  let LHS := ∑ S : Finset ι, (2:ℝ)^miss S * Real.exp (maxEig (sectorAverage_herm (S := S) hH))
  have hm : AntitoneOn N (Ioo (0:ℝ) 1) := actual_partition_antitone hH ha
  have hr : Tendsto N (𝓝[<] (1:ℝ)) (𝓝 (LHS / (phi+2)^n)) := by
    apply Tendsto.div
    ·
      unfold F partition LHS
      apply tendsto_finsetSum
      intro S _
      exact (clock_phi_right.2.pow _).mul (sector_right hH)
    · exact clock_phi_right.1.pow _
    · exact pow_ne_zero _ (ne_of_gt (by linarith [phi_pos]))
  have hYc : ContinuousAt (Y a) 0 := by unfold Y; fun_prop (disch := norm_num)
  have hY0 : Y a 0 = a := by simp [Y]
  have hLc : ContinuousAt (L a) 0 := by
    unfold L u
    have h : ContinuousAt (fun t => 1 + Real.exp (-2*Y a t)) 0 := by fun_prop
    fun_prop (disch := positivity)
  have hzc : ContinuousAt (fun t => zz (Y a t)) 0 := by
    unfold zz u
    fun_prop (disch := positivity)
  have hDc : ContinuousAt (D a) 0 := by
    unfold D
    exact (hLc.mul hzc).div continuousAt_const (clock_geometry ha).2.1.ne'
  have hWc : ContinuousAt (W a) 0 := hDc.sub hLc
  have hW0 : W a 0 = 0 := (clock_at_zero a ha).2.2
  have hTc (S : Finset ι) : ContinuousAt (T S) 0 := by
    let hS := sectorAverage_herm (S := S) hH
    have he : T S = fun t => Real.exp ((1-t)*Real.log (z hS.eigenvalues (1-t))) := by
      funext t
      exact thermalWeight_eq_exp hS _
    rw [he]
    have hz : ContinuousAt (fun t : ℝ => z hS.eigenvalues (1-t)) 0 := by
      unfold z
      exact tendsto_finsetSum _ (fun i _ =>
        (show ContinuousAt (fun t : ℝ => Real.exp (hS.eigenvalues i / (1-t))) 0 by
          fun_prop (disch := norm_num)).tendsto)
    have hzpos : 0 < z hS.eigenvalues (1 - 0) := z_pos _ _
    have hlog := hz.log hzpos.ne'
    fun_prop
  have hf₀ : F 0 = RHS := by
    unfold F partition
    rw [Finset.sum_eq_single Finset.univ]
    · unfold miss T
      rw [Finset.card_univ,Nat.sub_self,pow_zero,one_mul,sub_zero,sector_zero]
      have he := sectorAverage_self H
      exact PlatypusOneSiteBudget.traceExp_congr _ _ he
    · intro S _ hS
      have hd : 0 < miss S := Nat.sub_pos_of_lt
        (lt_of_le_of_ne (Finset.card_le_univ S) (fun h => hS ((Finset.card_eq_iff_eq_univ S).mp h)))
      rw [hW0,zero_pow hd.ne',zero_mul]
    · simp
  have hFc : ContinuousAt F 0 := by
    unfold F partition
    exact tendsto_finsetSum _ (fun S _ => ((hWc.pow _).mul (hTc S)).tendsto)
  have hl : Tendsto N (𝓝[>] (0:ℝ)) (𝓝 (RHS / ((phi+2)/phi)^n)) := by
    have hd0 : D a 0 ≠ 0 := (D_pos ha (by norm_num)).ne'
    have h := (hFc.div (hDc.pow n) (pow_ne_zero _ hd0)).tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    change Tendsto N (𝓝[>] (0:ℝ)) (𝓝 (F 0 / D a 0 ^ n)) at h
    rw [hf₀, show D a 0 = (phi+2)/phi from clock_at_zero_phi] at h
    exact h
  let t₀ : ℝ := 1/2
  have ht₀ : t₀ ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num [t₀]
  have hnR : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo t₀ 1 := Ioo_mem_nhdsLT ht₀.2
  have hnL : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 t₀ := Ioo_mem_nhdsGT ht₀.1
  have hu₀ : LHS / (phi+2)^n ≤ N t₀ := le_of_tendsto hr
    (hnR.mono (fun t ht => hm ht₀ ⟨ht₀.1.trans ht.1,ht.2⟩ ht.1.le))
  have hl₀ : N t₀ ≤ RHS / ((phi+2)/phi)^n := ge_of_tendsto hl
    (hnL.mono (fun t ht => hm ⟨ht.1,ht.2.trans ht₀.2⟩ ht₀ ht.2.le))
  have h := hu₀.trans hl₀
  rw [div_pow, div_div_eq_mul_div] at h
  have hp : 0 < (phi+2)^n := pow_pos (by linarith [phi_pos]) _
  have hh := (div_le_div_iff_of_pos_right hp).mp h
  simpa only [LHS, RHS, n, mul_comm] using hh

#print axioms erasure_sector_trace
end PlatypusErasureTrace
