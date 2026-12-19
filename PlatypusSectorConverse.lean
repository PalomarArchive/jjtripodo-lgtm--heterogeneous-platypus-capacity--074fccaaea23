module
public import PlatypusErasureTrace
public import PlatypusSmoothEnvironment

@[expose] public section
namespace PlatypusSectorConverse
open Matrix Finset
open PlatypusErasureTrace PlatypusSectorAverage PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusSmoothEnvironment PlatypusOptimizerSpectrum
open PlatypusMarkedSums
open scoped ComplexOrder

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem finite_logsum (p a : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (∑ i, p i * (a i - Real.log (p i))) ≤ Real.log (∑ i, Real.exp (a i)) := by
  let Z := ∑ i, Real.exp (a i)
  have hz : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  let q (i : κ) := Real.exp (a i)/Z
  have hq (i : κ) : 0 < q i := div_pos (Real.exp_pos _) hz
  have h1 : ∑ i, q i = 1 := by
    unfold q
    rw [← Finset.sum_div]
    exact div_self hz.ne'
  have hloc (i : κ) : p i*(a i-Real.log (p i)) ≤ p i*Real.log Z + (q i-p i) := by
    rcases eq_or_lt_of_le (hp i) with he | hpos
    · rw [← he]
      simp [hq i |>.le]
    · have ht := Real.log_le_sub_one_of_pos (div_pos (hq i) hpos)
      have he : Real.log (q i/p i) = a i - Real.log Z - Real.log (p i) := by
        unfold q
        rw [Real.log_div (hq i).ne' hpos.ne',Real.log_div (Real.exp_pos _).ne' hz.ne',Real.log_exp]
      rw [he] at ht
      have hb := mul_le_mul_of_nonneg_left ht hpos.le
      have hcancel : p i*(q i/p i - 1) = q i-p i := by
        field_simp [hpos.ne']
      rw [hcancel] at hb
      nlinarith only [hb]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset κ)) (fun i _ => hloc i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, hp1,h1] at h
  simpa using h

variable [DecidableEq κ]

theorem trace_energy_le_max {A H : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (htr : A.trace.re = 1) (hH : H.IsHermitian) :
    (A*H).trace.re ≤ maxEig hH := by
  have hs : ∑ i, spectralWeight A hH i = 1 := by
    have hx := trace_spectralMatrix A hH (fun _ => 1)
    rw [spectralMatrix_const, Complex.ofReal_one,one_smul,mul_one,htr] at hx
    simpa only [one_mul] using hx.symm
  have ht : (A*H).trace.re = ∑ i, hH.eigenvalues i * spectralWeight A hH i := by
    have h := trace_spectralMatrix A hH id
    rwa [spectralMatrix_id] at h
  rw [ht, ← mul_one (maxEig hH), ← hs, Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ =>
    mul_le_mul_of_nonneg_right (Finset.le_sup' hH.eigenvalues (Finset.mem_univ _))
      (spectralWeight_nonneg hA hH _))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entropic converse for an actual erasure-sector ensemble, including singular
environment density. The one linear assumption is the explicitly stated sector
pairing; this lemma does not assume a quantum optimization or a variational equality. -/
theorem erasure_ensemble_converse
    (p : Finset ι → ℝ) (hp : ∀ S, 0 ≤ p S) (hp1 : ∑ S, p S = 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1)
    {η : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ}
    (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ,
      (η*H).trace.re = ∑ S, p S * (ω S * sectorAverage (S := S) H).trace.re) :
    (∑ S : Finset ι, p S*((miss S : ℝ)*Real.log 2 - Real.log (p S))) -
        matEntropy hη.isHermitian ≤ (Fintype.card ι : ℝ) * Real.log phi := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨H,hH,hHtr,hSmooth⟩ := matrix_smooth_witness hη hη1 hδ
  rw [hpair H] at hSmooth
  let a (S : Finset ι) := (miss S : ℝ)*Real.log 2 +
    maxEig (sectorAverage_herm (S := S) hH)
  have hsum := finite_logsum p a hp hp1
  have hbound : (∑ S : Finset ι, p S*((miss S : ℝ)*Real.log 2 - Real.log (p S))) +
      (∑ S, p S * (ω S * sectorAverage (S := S) H).trace.re) ≤
        ∑ S, p S*(a S-Real.log (p S)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have h := mul_le_mul_of_nonneg_left
      (trace_energy_le_max (hω S) (hω1 S) (sectorAverage_herm (S := S) hH)) (hp S)
    change p S * (ω S * sectorAverage (S := S) H).trace.re ≤
      p S*maxEig (sectorAverage_herm (S := S) hH) at h
    unfold a
    linarith [h]
  have htrace := erasure_sector_trace hH
  rw [hHtr,mul_one] at htrace
  have he : (∑ S : Finset ι, Real.exp (a S)) =
      ∑ S : Finset ι, (2:ℝ)^miss S * Real.exp (maxEig (sectorAverage_herm (S := S) hH)) := by
    apply Finset.sum_congr rfl
    intro S _
    unfold a
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hz : 0 < ∑ S : Finset ι, Real.exp (a S) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hf := Real.log_le_log hz (he.trans_le htrace)
  rw [Real.log_pow] at hf
  linarith

#print axioms erasure_ensemble_converse
end PlatypusSectorConverse
