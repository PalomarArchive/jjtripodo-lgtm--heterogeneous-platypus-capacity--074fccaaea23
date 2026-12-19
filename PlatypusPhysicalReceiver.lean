module
public import PlatypusPhysicalDecompose
public import PlatypusProductEntropy

@[expose] public section
namespace PlatypusPhysicalReceiver
set_option maxHeartbeats 2200000
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors PlatypusPhysicalDensity
open PlatypusSectorAverage PlatypusSectorCoefficients PlatypusSectorEnsemble
open PlatypusConcreteBudget PlatypusMarkedSums PlatypusPhysicalDecompose
open PlatypusOptimizerSpectrum PlatypusDiagonalFunctional PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def receiverRaw (ρ : Matrix (ι → A) (ι → A) ℂ) : Matrix (ι → B) (ι → B) ℂ := receiver ca ρ

noncomputable def recvMass (ρ : Matrix (ι → A) (ι → A) ℂ) (b : ι → B) : ℝ :=
    ((1/2:ℝ)^miss (outSector b)) * sectorMass ρ (outSector b)

omit [Fintype ι] in
theorem compression_psd {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    (compression ρ S).PosSemidef := hρ.submatrix (inWord S)

omit [Fintype ι] in
theorem compression_trace {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) (S : Finset ι) :
    ((sectorMass ρ S : ℝ) : ℂ) = (compression ρ S).trace := by
  have h := (RCLike.nonneg_iff.mp (compression_psd hρ S).trace_nonneg).2
  apply Complex.ext
  · simp [sectorMass]
  · change 0 = RCLike.im (compression ρ S).trace
    exact h.symm

theorem outputBlock_word (S : Finset ι) (x : Spin (Finset.univ \ S)) (k : ι) :
    outputBlock (outWord S x k) = decide (k ∉ S) := by
  unfold outputBlock outWord
  by_cases h : k ∈ S
  · simp [h]
  · have hk : k ∈ (Finset.univ : Finset ι) \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
    cases he : x ⟨k,hk⟩ <;> simp [h,he]

theorem outWord_eq_blocks (S T : Finset ι) (b : Spin (Finset.univ \ S))
    (d : Spin (Finset.univ \ T)) :
    (fun k => outputBlock (outWord S b k)) = (fun k => outputBlock (outWord T d k)) ↔ S=T := by
  simp only [outputBlock_word,funext_iff,decide_eq_decide,not_iff_not]
  exact Finset.ext_iff.symm

theorem receiver_same_sector {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef)
    (S : Finset ι) (x y : Spin (Finset.univ \ S)) :
    receiver ca (inputPinch ρ) (outWord S x) (outWord S y) =
       if x=y then (recvMass ρ (outWord S x) : ℂ) else 0 := by
  unfold receiver
  rw [collapse_inputs,Finset.sum_eq_single S]
  · simp_rw [recv_same_prod]
    by_cases he : x=y
    · subst y
      simp only [true_and,ite_true,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ]
      unfold recvMass
      rw [outSector_word,Complex.ofReal_mul,compression_trace hρ]
      simp [Matrix.trace,Matrix.diag, Finset.mul_sum]
    · simp [he]
  · intro T _ h
    simp [recv_cross_prod (Ne.symm h)]
  · simp

theorem receiver_diagonal {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    (receiver ca (inputPinch ρ) : Matrix (ι → B) (ι → B) ℂ) =
      diagonal (fun b => (recvMass ρ b : ℂ)) := by
  ext b d
  obtain ⟨x,rfl⟩ := outputEquiv.surjective b
  obtain ⟨y,rfl⟩ := outputEquiv.surjective d
  rcases x with ⟨S,x⟩
  rcases y with ⟨T,y⟩
  change receiver ca (inputPinch ρ) (outWord S x) (outWord T y) = _
  by_cases h : S=T
  · subst T
    rw [receiver_same_sector hρ]
    change _ = if outWord S x = outWord S y then _ else 0
    by_cases he : x=y
    · subst y; simp only [ite_true]; rfl
    · have hh : outWord S x ≠ outWord S y := fun H => he (outWord_inj S H)
      rw [ite_eq_right he,ite_eq_right hh]
  · have hd : outWord S x ≠ outWord T y := fun he => h (by
      simpa only [outSector_word] using congrArg outSector he)
    rw [receiver_inputPinch ca ρ, outputPinch, ite_eq_right (fun h' => h ((outWord_eq_blocks S T x y).mp h'))]
    change 0 = if outWord S x = outWord T y then _ else 0
    rw [ite_eq_right hd]

#print axioms receiver_diagonal
end PlatypusPhysicalReceiver
