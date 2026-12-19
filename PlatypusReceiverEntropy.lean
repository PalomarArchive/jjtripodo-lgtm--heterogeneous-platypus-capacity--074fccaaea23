module
public import PlatypusDiagonalBound
public import PlatypusNormalizedEnsemble

@[expose] public section
namespace PlatypusReceiverEntropy
set_option maxHeartbeats 2400000
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusPhysicalDensity
open PlatypusSectorAverage PlatypusSectorCoefficients PlatypusSectorEnsemble
open PlatypusConcreteBudget PlatypusMarkedSums PlatypusPhysicalDecompose PlatypusPhysicalReceiver
open PlatypusDiagonalFunctional PlatypusProductEntropy PlatypusNormalizedEnsemble
open PlatypusDiagonalBound PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diag_receiver_eq {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    diagReal (receiverRaw ρ) = recvMass ρ := by
  funext b
  have h := congrFun (congrFun (receiver_diagonal hρ) b) b
  have ha := congrFun (congrFun (receiver_inputPinch ca ρ) b) b
  rw [ha] at h
  rw [show outputPinch (receiver ca ρ) b b = receiver ca ρ b b from by simp [outputPinch]] at h
  simpa only [diagReal,receiverRaw,diagonal_apply_eq,Complex.ofReal_re] using congrArg Complex.re h

theorem sum_outputs (f : (ι → B) → ℝ) :
    (∑ b, f b) = ∑ S : Finset ι, ∑ b : Spin (Finset.univ \ S), f (outWord S b) :=
  ((outputEquiv (ι := ι)).bijective.sum_comp f).symm.trans
    (Fintype.sum_sigma' (fun S (b : Spin (Finset.univ \ S)) => f (outWord S b)))

theorem card_spins (S : Finset ι) : Fintype.card (Spin (Finset.univ \ S)) = 2 ^ miss S := by
  change Fintype.card ({i // i ∈ (Finset.univ : Finset ι) \ S} → Bool) = _
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  rfl

theorem uniform_log (p : ℝ) (hp : 0 ≤ p) (n : ℕ) :
    2^n * (((1/2:ℝ)^n*p) * Real.log ((1/2:ℝ)^n*p)) =
      p*(Real.log p - n*Real.log 2) := by
  rcases hp.eq_or_lt with he | h
  · simp [← he]
  · have hw : 0 < (1/2:ℝ)^n := pow_pos (by norm_num) _
    rw [Real.log_mul hw.ne' h.ne', Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]
    have hh : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
    rw [← mul_assoc, ← mul_assoc, hh, one_mul]
    ring

theorem explicit_entropy {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    matEntropy (rd_herm (recvMass ρ)) =
      ∑ S : Finset ι, sectorMass ρ S * ((miss S : ℝ)*Real.log 2 - Real.log (sectorMass ρ S)) := by
  rw [diagonal_entropy, sum_outputs, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [recvMass,outSector_word, Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    card_spins, Nat.cast_pow, Nat.cast_ofNat]
  rw [uniform_log _ (sectorMass_nonneg hρ S)]
  ring

theorem receiver_entropy_upper {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    matEntropy (receiver_psd hρ).isHermitian ≤
      ∑ S : Finset ι, sectorMass ρ S * ((miss S : ℝ)*Real.log 2 - Real.log (sectorMass ρ S)) := by
  have h := entropy_le_diagonal (X := receiverRaw ρ) (receiver_psd hρ)
  rw [show (matEntropy (rd_herm (diagReal (receiverRaw ρ)))) = matEntropy (rd_herm (recvMass ρ)) from by
    exact congrArg (fun p => matEntropy (rd_herm p)) (diag_receiver_eq hρ), explicit_entropy hρ] at h
  exact h

#print axioms receiver_entropy_upper
end PlatypusReceiverEntropy
