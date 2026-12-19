module


public import PhysicalDPIInput
public import PlatypusFrenkelDPI
public import PlatypusDiagonalFunctional
public import PlatypusBlockEntropy
public import PlatypusGibbsDensity
public import PlatypusPauliBlocks
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HeterogeneousPlatypus
open PlatypusSpectralEffects PlatypusFrenkelEntropy
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effect_diagonal_re (P : Matrix Bool Bool ℂ) (hP : Effect P) (b : Bool) :
    (P b b).re ∈ Set.Icc (0:ℝ) 1 := by
  let e : Bool → ℂ := fun j => if j = b then 1 else 0
  have hn : sqNorm e = 1 := by cases b <;> simp [sqNorm, e]
  have hq : quad P e = P b b := by cases b <;> simp [quad, e]
  have hh := diag_test hP hn
  rwa [hq] at hh

theorem lift_general_effect (P : Matrix Bool Bool ℂ) (hP : Effect P) :
    Effect (liftEffect (ι := ι) P) := by
  intro z
  change (qForm (liftEffect P) z).re ∈ Set.Icc (0:ℝ) (sqNorm z)
  rw [liftEffect_qForm]
  have hterm (i : ι × Bool) :
      (star (z i) * P i.2 i.2 * z i).re = (P i.2 i.2).re * Complex.normSq (z i) := by
    have he : star (z i) * P i.2 i.2 * z i = P i.2 i.2 * (z i * star (z i)) := by ring
    rw [he]
    change (P i.2 i.2 * (z i * (starRingEnd ℂ) (z i))).re = _
    rw [Complex.mul_conj]
    simp [Complex.mul_re]
  change Complex.reAddGroupHom (∑ i, _) ∈ Set.Icc (0:ℝ) (sqNorm z)
  rw [map_sum]
  change (∑ i, (star (z i) * P i.2 i.2 * z i).re) ∈ Set.Icc (0:ℝ) (sqNorm z)
  simp only [hterm]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (effect_diagonal_re P hP i.2).1
      (Complex.normSq_nonneg _)), ?_⟩
  exact Finset.sum_le_sum (fun i _ => by
    simpa using mul_le_mul_of_nonneg_right (effect_diagonal_re P hP i.2).2 (Complex.normSq_nonneg (z i)))

theorem measurement_pairing (A : Matrix (ι × Bool) (ι × Bool) ℂ)
    (P : Matrix Bool Bool ℂ) :
    pairing A (liftEffect P) = pairing (measureSite A) P := by
  exact congrArg Complex.re (measurement_pair A P)

theorem relativeEntropy_measureSite [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.PosSemidef)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (measureSite (pureLift W)) (measureSite M)
      (measureSite_posSemidef _ (pureLift_posSemidef W hW)).isHermitian
      (measureSite_posDef M hM).isHermitian ≤
    entropyDifference (pureLift W) M (pureLift_posSemidef W hW).isHermitian hM.isHermitian := by
  refine PlatypusFrenkelDPI.relativeEntropy_postprocess
    (pureLift_posSemidef W hW) hM.posSemidef
    (measureSite_posSemidef _ (pureLift_posSemidef W hW)) (measureSite_posDef M hM).posSemidef
    (fun i hi => ?_) (fun i hi => ?_) (congrArg Complex.re (measureSite_trace _)) ?_
  · exact ((hM.eigenvalues_pos i).ne' hi).elim
  · exact (((measureSite_posDef M hM).eigenvalues_pos i).ne' hi).elim
  · intro P hP
    exact ⟨liftEffect P, lift_general_effect P hP, measurement_pairing _ _, measurement_pairing _ _⟩


open PlatypusDiagonalFunctional

theorem entropyDifference_realDiagonal {J : Type*} [Fintype J] [DecidableEq J]
    (a b : J → ℝ) (ha : (rd a).IsHermitian) (hb : (rd b).IsHermitian) :
    entropyDifference (rd a) (rd b) ha hb
      = (∑ j, a j * Real.log (a j)) - ∑ j, a j * Real.log (b j) := by
  unfold entropyDifference
  rw [spectral_diagonal, spectral_diagonal, rd_trace_mul, rd_trace_mul]
  rfl

omit [DecidableEq ι] in
theorem relativeEntropy_measureSite_exact [Nonempty ι]
    (W : Matrix ι ι ℂ) (hW : W.PosSemidef) (hw : W.trace = 1)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (measureSite (pureLift W)) (measureSite M)
      (measureSite_posSemidef _ (pureLift_posSemidef W hW)).isHermitian
      (measureSite_posDef M hM).isHermitian = -Real.log (opTrace (siteBlock M false)).re := by
  let a : Bool → ℝ := fun b => if b then 0 else 1
  let b : Bool → ℝ := fun s => (opTrace (siteBlock M s)).re
  have hA : measureSite (pureLift W) = rd a := by
    rw [measureSite_pureLift]
    change opTrace W = 1 at hw
    rw [hw]
    ext i j
    cases i <;> cases j <;> simp [rd, a]
  have hB : measureSite M = rd b := by
    ext i j
    by_cases hij : i = j
    · subst j
      have hn : 0 ≤ opTrace (siteBlock M i) := by
        exact Finset.sum_nonneg (fun k _ => hM.posSemidef.diag_nonneg (i := (k,i)))
      have hi := (Complex.nonneg_iff.mp hn).2
      simp only [measureSite, Matrix.diagonal_apply_eq, rd, ite_true, b]
      exact Complex.ext rfl hi.symm
    · simp [measureSite, rd, hij]
  have he : ∀ (ha : (measureSite (pureLift W)).IsHermitian) (hb : (measureSite M).IsHermitian),
      entropyDifference _ _ ha hb = -Real.log (b false) := by
    rw [hA, hB]
    intro ha hb
    rw [entropyDifference_realDiagonal]
    simp [a]
  exact he _ _


open PlatypusMatrixLogWeights PlatypusTraceExpVariational PlatypusBlockEntropy
open PlatypusGibbsDensity PlatypusSpectralComposition PlatypusPauliBlocks

theorem pureLift_entropy (W : Matrix ι ι ℂ) (hW : W.PosSemidef) :
    matEntropy (pureLift_posSemidef W hW).isHermitian = matEntropy hW.isHermitian := by
  let A : Bool → Matrix ι ι ℂ := fun b => if b then 0 else W
  have hA (b : Bool) : (A b).IsHermitian := by cases b <;> simp [A, hW.isHermitian]
  have he : pureLift W = Matrix.blockDiagonal A := by
    ext ⟨i,b⟩ ⟨j,c⟩
    cases b <;> cases c <;> simp [pureLift, A, Matrix.blockDiagonal_apply]
  have hz : ∀ h : (0 : Matrix ι ι ℂ).IsHermitian, matEntropy h = 0 := by
    intro h
    simp [matEntropy]
  have aux : ∀ h : (pureLift W).IsHermitian, matEntropy h = matEntropy hW.isHermitian := by
    rw [he]
    intro h
    change matEntropy (block_hermitian A hA) = _
    rw [block_entropy A hA, Fintype.sum_bool]
    have ht : matEntropy (hA true) = 0 := hz _
    rw [ht, zero_add]
  exact aux _

theorem pureLift_entropyDifference (W : Matrix ι ι ℂ) (hW : W.PosSemidef)
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    entropyDifference (pureLift W) M (pureLift_posSemidef W hW).isHermitian hM.isHermitian
      = -(matEntropy hW.isHermitian +
        (W * siteBlock (spectralMatrix hM.isHermitian Real.log) false).trace.re) := by
  have hPair := congrArg Complex.re (pureLift_pair W (spectralMatrix hM.isHermitian Real.log))
  change (pureLift W * spectralMatrix hM.isHermitian Real.log).trace.re =
    (W * siteBlock (spectralMatrix hM.isHermitian Real.log) false).trace.re at hPair
  have he := pureLift_entropy W hW
  unfold entropyDifference matEntropy at *
  rw [hPair]
  linarith

noncomputable def compressedLog
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) : Matrix ι ι ℂ :=
  siteBlock (spectralMatrix hM.isHermitian Real.log) false

theorem compressedLog_hermitian
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    (compressedLog M hM).IsHermitian := by
  unfold compressedLog
  change (siteBlocks (spectralMatrix hM.isHermitian Real.log) false).IsHermitian
  apply siteBlocks_hermitian
  rw [form_eq]
  exact Matrix.isHermitian_mul_mul_conjTranspose _ (rd_hermitian _)

theorem gibbs_compressed_trace_le_born [Nonempty ι]
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) :
    (matExp (compressedLog_hermitian M hM)).trace.re ≤ (opTrace (siteBlock M false)).re := by
  let hH := compressedLog_hermitian M hM
  let W := gibbs hH
  have hW : W.PosSemidef := (gibbs_pd hH).posSemidef
  have hWt : W.trace = 1 := gibbs_trace hH
  have hd := relativeEntropy_measureSite W hW M hM
  rw [relativeEntropy_measureSite_exact W hW hWt M hM, pureLift_entropyDifference W hW M hM] at hd
  have hg := gibbs_attain hH
  change (W * compressedLog M hM).trace.re + matEntropy hW.isHermitian = _ at hg
  change -Real.log (opTrace (siteBlock M false)).re ≤
    -(matEntropy hW.isHermitian + (W * compressedLog M hM).trace.re) at hd
  have hc : 0 < (opTrace (siteBlock M false)).re :=
    (Complex.pos_iff.mp ((measureSite_posDef M hM).diag_pos (i := false))).1
  by_contra! hh
  have ht := Real.log_lt_log hc hh
  linarith


end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.effect_diagonal_re
#print axioms HeterogeneousPlatypus.lift_general_effect
#print axioms HeterogeneousPlatypus.relativeEntropy_measureSite

#print axioms HeterogeneousPlatypus.entropyDifference_realDiagonal
#print axioms HeterogeneousPlatypus.relativeEntropy_measureSite_exact

#print axioms HeterogeneousPlatypus.pureLift_entropy
#print axioms HeterogeneousPlatypus.pureLift_entropyDifference
#print axioms HeterogeneousPlatypus.compressedLog_hermitian
#print axioms HeterogeneousPlatypus.gibbs_compressed_trace_le_born
