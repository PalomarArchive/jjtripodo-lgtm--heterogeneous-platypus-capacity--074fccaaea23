module
public import PlatypusPhysicalReceiver

@[expose] public section
namespace PlatypusNormalizedEnsemble
set_option maxHeartbeats 1600000
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusPhysicalDensity
open PlatypusSectorAverage PlatypusSectorCoefficients PlatypusSectorEnsemble
open PlatypusConcreteBudget PlatypusMarkedSums PlatypusPhysicalDecompose PlatypusPhysicalReceiver
open PlatypusDiagonalFunctional PlatypusProductEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem sectorMass_nonneg {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    0 ≤ sectorMass ρ S := (RCLike.nonneg_iff.mp (compression_psd hρ S).trace_nonneg).1

noncomputable def zeroSpinDensity (S : Finset ι) : Matrix (Spin S) (Spin S) ℂ :=
  ((Fintype.card (Spin S) : ℂ)⁻¹) • (1 : Matrix (Spin S) (Spin S) ℂ)

omit [Fintype ι] in
theorem zeroSpinDensity_psd (S : Finset ι) : (zeroSpinDensity S).PosSemidef := by
  unfold zeroSpinDensity
  exact PosSemidef.one.smul (inv_nonneg.mpr (by norm_num))

omit [Fintype ι] in
theorem zeroSpinDensity_trace (S : Finset ι) : (zeroSpinDensity S).trace = 1 := by
  unfold zeroSpinDensity
  rw [Matrix.trace_smul,Matrix.trace_one,smul_eq_mul, inv_mul_cancel₀]
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Spin S)).ne'

noncomputable def normBlock (ρ : Matrix (ι → A) (ι → A) ℂ) (S : Finset ι) :
    Matrix (Spin S) (Spin S) ℂ :=
  if sectorMass ρ S = 0 then zeroSpinDensity S else ((sectorMass ρ S : ℂ)⁻¹) • compression ρ S

omit [Fintype ι] in
theorem normBlock_psd {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    (normBlock ρ S).PosSemidef := by
  unfold normBlock
  split
  · exact zeroSpinDensity_psd S
  · apply (compression_psd hρ S).smul
    exact inv_nonneg.mpr (Complex.zero_le_real.mpr (sectorMass_nonneg hρ S))

omit [Fintype ι] in
theorem normBlock_trace {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    (normBlock ρ S).trace = 1 := by
  unfold normBlock
  split
  · exact zeroSpinDensity_trace S
  · rename_i h
    rw [Matrix.trace_smul, ← compression_trace hρ, smul_eq_mul, inv_mul_cancel₀]
    exact_mod_cast h

omit [Fintype ι] in
theorem compression_recover {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    ((sectorMass ρ S : ℂ)) • normBlock ρ S = compression ρ S := by
  unfold normBlock
  split
  · rename_i h
    have ht : (compression ρ S).trace = 0 := by
      rw [← compression_trace hρ,h,Complex.ofReal_zero]
    rw [h, Complex.ofReal_zero,zero_smul,(compression_psd hρ S).trace_eq_zero_iff.mp ht]
  · rename_i h
    rw [smul_smul, mul_inv_cancel₀,one_smul]
    exact_mod_cast h

theorem liftDensity_smul (S : Finset ι) (w : ℂ) (M : Matrix (Spin S) (Spin S) ℂ) :
    liftDensity (Finset.subset_univ S) (w • M) = w • liftDensity (Finset.subset_univ S) M := by
  ext e e'
  change liftDensity (Finset.subset_univ S) (w • M) e e' = w * liftDensity (Finset.subset_univ S) M e e'
  rw [liftDensity_entry,liftDensity_entry]
  split
  · simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · simp

theorem environment_mixture {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.submatrix (environment ca ρ : Matrix (ι → E) (ι → E) ℂ)
      environmentEquiv environmentEquiv = mixture (sectorMass ρ) (normBlock ρ) := by
  rw [environment_decompose]
  unfold mixture
  apply Finset.sum_congr rfl
  intro S _
  rw [← liftDensity_smul, compression_recover hρ S]

#print axioms environment_mixture
end PlatypusNormalizedEnsemble
