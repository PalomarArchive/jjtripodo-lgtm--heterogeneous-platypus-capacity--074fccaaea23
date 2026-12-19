module

public import PhysicalHeterogeneousTensorFlow
public import PlatypusSectorConverse

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset
open scoped ComplexOrder
open PlatypusSectorAverage PlatypusMatrixLogWeights
open PlatypusTraceExpVariational PlatypusSmoothEnvironment PlatypusOptimizerSpectrum
open PlatypusSectorConverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem biased_erasure_ensemble_converse
    (p : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1)
    (m : Finset ι → ℝ) (hm : ∀ S, 0 ≤ m S) (hm1 : ∑ S, m S = 1)
    (ω : ∀ S : Finset ι, Matrix (Spin S) (Spin S) ℂ)
    (hω : ∀ S, (ω S).PosSemidef) (hω1 : ∀ S, (ω S).trace.re = 1)
    {η : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ}
    (hη : η.PosSemidef) (hη1 : η.trace.re = 1)
    (hpair : ∀ H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ,
      (η*H).trace.re = ∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re)
    (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1)
    (hpos : ∀ i, 0 ≤ x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))
    (hopt : ∀ i u, u ∈ Set.Icc (0:ℝ) 1 →
      u + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 u ≤
      x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i)) :
    (∑ S : Finset ι, m S*((∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) - Real.log (m S))) -
      matEntropy hη.isHermitian ≤
      Real.log (∏ i, (x i + Real.exp (Real.binEntropy (p i))*beadPower (p i) 1 (x i))) := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨H,hH,hHtr,hSmooth⟩ := matrix_smooth_witness hη hη1 hδ
  rw [hpair H] at hSmooth
  let d i := Real.exp (Real.binEntropy (p i))
  let a (S : Finset ι) := (∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) +
    maxEigHet (biasedSectorAverage_herm p (S := S) hH)
  have hsum := finite_logsum m a hm hm1
  have hbound : (∑ S : Finset ι, m S*((∑ i ∈ Finset.univ \ S, Real.binEntropy (p i)) - Real.log (m S))) +
      (∑ S, m S * (ω S * biasedSectorAverage p (S := S) H).trace.re) ≤
        ∑ S, m S*(a S-Real.log (m S)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have h := mul_le_mul_of_nonneg_left
      (trace_energy_le_max (hω S) (hω1 S) (biasedSectorAverage_herm p (S := S) hH)) (hm S)
    change m S * (ω S * biasedSectorAverage p (S := S) H).trace.re ≤
      m S*maxEigHet (biasedSectorAverage_herm p (S := S) hH) at h
    unfold a
    linarith only [h]
  obtain ⟨y,hy,hyopt,hybound⟩ := heterogeneous_weighted_matrix_tensor_bound p d hH hp
    (fun _ => Real.exp_pos _)
  rw [hHtr,one_mul] at hybound
  have he : (∑ S : Finset ι, Real.exp (a S)) =
      ∑ S : Finset ι, (∏ i ∈ Finset.univ \ S, d i) *
        Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH)) := by
    apply Finset.sum_congr rfl
    intro S _
    unfold a
    rw [Real.exp_add, Real.exp_sum]
  have hprod : (∏ i, (y i + d i * beadPower (p i) 1 (y i))) ≤
      ∏ i, (x i + d i * beadPower (p i) 1 (x i)) := by
    apply Finset.prod_le_prod₀
    · intro i _
      have h := hyopt i (x i) (hx i)
      exact (hpos i).trans h
    · intro i _
      exact hopt i (y i) ⟨(le_trans (by norm_num) (hp i).1).trans (hy i).1.le,(hy i).2.le⟩
  have hz : 0 < ∑ S : Finset ι, Real.exp (a S) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hf := Real.log_le_log hz ((he.trans_le hybound).trans hprod)
  dsimp only [d] at hf
  linarith only [hSmooth,hbound,hsum,hf]

#print axioms biased_erasure_ensemble_converse
end HeterogeneousPlatypus