module


public import PhysicalBiasedLocalBudget
public import PhysicalBiasedSurvival
public import PlatypusTensorBudget
public import PlatBiasedJensen
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix PlatypusConcreteBudget PlatypusOneSiteBudget PlatypusPauliBlocks
open PlatypusComplementBasis PlatypusTwoSiteTransport PlatypusBalancedLift
open PlatypusTraceExpVariational PlatypusLocalBasis PlatypusBalancedDensityLocal
open PlatypusMatrixLogWeights PlatypusUnitaryEntropy PlatypusSurvivingBlocks
open PlatypusFixedPinchDPI PlatypusTensorBudget
open scoped ComplexOrder
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
theorem biasedGeom_congr (p : ℝ) {X Y : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hx : X.PosDef) (hy : Y.PosDef) (he : X = Y) :
    biasedGeom p hx = biasedGeom p hy := by subst Y; rfl

theorem biasedGeom_reindex_rest (p : ℝ) (e : κ ≃ ι) {A : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hA : A.PosDef) :
    let E := e.prodCongr (Equiv.refl Bool)
    biasedGeom p (hA.submatrix E.injective) = biasedGeom p hA := by
  dsimp only
  let E := e.prodCongr (Equiv.refl Bool)
  let hB := hA.submatrix E.injective
  have he : biasedLog p _ hB = (biasedLog p A hA).submatrix e e := by
    rw [biasedLog_eq p _ hB, biasedLog_eq p A hA, spectral_reindex hA.isHermitian E hB.isHermitian]
    rfl
  let hC : ((biasedLog p A hA).submatrix e e).IsHermitian :=
    he ▸ biasedLog_hermitian p _ hB
  unfold biasedGeom
  rw [traceExp_congr _ hC he]
  unfold matExp
  rw [spectral_reindex (biasedLog_hermitian p A hA) e hC, trace_reindex]

omit [Fintype κ] [DecidableEq κ] in
theorem biasedGeom_rest_unitary (p : ℝ)
    {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.PosDef)
    {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) :
    let V := restLift U
    let hv := restLift_unitary hu
    biasedGeom p (conjugate_pd (U := V) hA hv (mul_eq_one_comm.mp hv)) = biasedGeom p hA := by
  dsimp only
  let V := restLift U
  have hv := restLift_unitary hu
  have hv' := mul_eq_one_comm.mp hv
  let hB := conjugate_pd (U := V) hA hv hv'
  have he : biasedLog p _ hB = U * biasedLog p _ hA * Uᴴ := by
    rw [biasedLog_eq p _ hB, biasedLog_eq p _ hA, spectral_conjugation hA.isHermitian _ _ hv hv']
    change (p : ℂ) • siteBlocks (restLift U * _ * (restLift U)ᴴ) false +
      ((1-p : ℝ) : ℂ) • siteBlocks (restLift U * _ * (restLift U)ᴴ) true =
      U * ((p : ℂ) • siteBlocks _ false + ((1-p : ℝ) : ℂ) • siteBlocks _ true) * Uᴴ
    rw [sandwich_blocks,sandwich_blocks]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
  unfold biasedGeom
  rw [traceExp_congr (biasedLog_hermitian p _ hB)
    (conjugate_herm (U := U) (biasedLog_hermitian p _ hA)) he]
  exact congrArg Complex.re (trace_exp_unitary _ _ hu (mul_eq_one_comm.mp hu))

omit [Fintype κ] [DecidableEq κ] in
theorem surviving_biased_bound [Nonempty ι] {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ} (hA : A.PosDef) :
    biasedGeom p hA ≤ (biasedGeom p (doubledBranch_pd hA false) +
      biasedGeom p (doubledBranch_pd hA true))/2 := by
  have hi := biasedGeom_rest_pinch hp hp1 (zMat : Matrix (ι × Bool) (ι × Bool) ℂ)
    (by rw [z_star,z_square]) hA
  have hP : (restPinch A).PosDef := positive_pinch hA restZ_unitary
  change biasedGeom p hA ≤ biasedGeom p hP at hi
  have hB (c : Bool) := doubledBranch_pd hA c
  have he := restPinch_eq A
  have hR : ((blockDiagonal (fun c => ((1/2 : ℝ) : ℂ) • doubledBranch A c)).submatrix
        swapSites swapSites).PosDef := he ▸ hP
  rw [biasedGeom_congr p hP hR he, biasedGeom_balanced_blocks p _ hB hR] at hi
  exact hi

noncomputable def geomHet : ∀ n, Density n → Fin n → ℝ → ℝ
  | 0, _, j, _ => Fin.elim0 j
  | _n+1, A, j, p => biasedGeom p (A.2.1.submatrix (pack j).injective)

theorem biased_site_pack_coherence {n : ℕ} (j : Fin (n+1)) (A : Density (n+2)) (p : ℝ) :
    let hM := A.2.1.submatrix (pack 0).injective
    geomHet (n+2) A j.succ p = biasedGeom p (hM.submatrix (twoPack j).injective) := by
  dsimp only
  let e := (pack (0 : Fin (n+1))).prodCongr (Equiv.refl Bool)
  let P := A.1.submatrix (pack j.succ) (pack j.succ)
  have hP := A.2.1.submatrix (pack j.succ).injective
  have hPe := hP.submatrix e.injective
  let M := A.1.submatrix (pack (0 : Fin (n+2))) (pack (0 : Fin (n+2)))
  have hM := A.2.1.submatrix (pack (0 : Fin (n+2))).injective
  have he : P.submatrix e e = M.submatrix (twoPack j) (twoPack j) := by
    ext ⟨⟨f,s⟩,t⟩ ⟨⟨g,u⟩,v⟩
    change A.1 (pack j.succ (pack 0 (f,s),t)) (pack j.succ (pack 0 (g,u),v)) =
      A.1 (pack 0 (twoPack j ((f,s),t))) (pack 0 (twoPack j ((g,u),v)))
    rw [packing_coherence, packing_coherence]
  change biasedGeom p hP = biasedGeom p (hM.submatrix (twoPack j).injective)
  rw [← biasedGeom_congr p hPe _ he]
  exact (biasedGeom_reindex_rest p (pack (0 : Fin (n+1))) hP).symm


theorem heterogeneous_tensor_step (n : ℕ) (A : Density (n+1)) (p : Fin (n+1) → ℝ)
    (hp : ∀ j, 1/2 ≤ p j) (hp1 : ∀ j, p j < 1) :
    ∃ R0 R1 : Density n, ∃ x ∈ Set.Icc (p 0) 1,
      geomHet (n+1) A 0 (p 0) ≤ x^(p 0)*(1-x)^(1-p 0) ∧
      Real.binEntropy x ≤ entropy (n+1) A - (entropy n R0 + entropy n R1)/2 ∧
      ∀ j : Fin n, geomHet (n+1) A j.succ (p j.succ) ≤
        (geomHet n R0 j (p j.succ) + geomHet n R1 j (p j.succ))/2 := by
  let M := A.1.submatrix (pack 0) (pack 0)
  have hM : M.PosDef := A.2.1.submatrix (pack 0).injective
  have ht : M.trace = 1 := (trace_reindex A.1 (pack 0)).trans A.2.2
  obtain ⟨V,hV,hB,hBt,hhalf,x,hx,hx1,hG,hS⟩ := physical_biased_local_budget hM ht (hp 0) (hp1 0)
  let B := localLift V * M * (localLift V)ᴴ
  change B.PosDef at hB
  let R (b : Bool) : Matrix (Config n) (Config n) ℂ := (2 : ℝ) • branch B b
  have hR (b : Bool) : (R b).PosDef :=
    (hB.submatrix (fun _ _ e => congrArg Prod.fst e)).smul (by norm_num)
  have hRt (b : Bool) : (R b).trace = 1 := by
    have hb : (branch B b).PosDef := hB.submatrix (fun _ _ e => congrArg Prod.fst e)
    have hf : (branch B b).trace = (1/2 : ℂ) := by
      have hh := (Complex.nonneg_iff.mp hb.posSemidef.trace_nonneg).2
      apply Complex.ext
      · change (siteBlocks B b).trace.re = ((1/2 : ℂ)).re
        norm_num
        exact hhalf b
      · simpa using hh.symm
    unfold R
    rw [Matrix.trace_smul, hf]
    norm_num [Algebra.smul_def]
  let D (b : Bool) : Density n := ⟨R b,hR b,hRt b⟩
  refine ⟨D false,D true,x,⟨hx,hx1.le⟩,hG,?_,?_⟩
  · change Real.binEntropy x ≤ matEntropy A.2.1.isHermitian -
        (matEntropy (hR false).isHermitian + matEntropy (hR true).isHermitian)/2
    rw [← entropy_reindex A.2.1.isHermitian (pack 0) hM.isHermitian]
    exact hS
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    intro j
    let E := twoPack j
    let Mj := M.submatrix E E
    let Bj := B.submatrix E E
    have hMj : Mj.PosDef := hM.submatrix E.injective
    have hBj : Bj.PosDef := hB.submatrix E.injective
    have hvj : (localLift V : Matrix (Config n × Bool) (Config n × Bool) ℂ)ᴴ *
        localLift V = 1 := by rw [lift_star,lift_mul,hV,lift_one]
    let U : Matrix (Config n × Bool) (Config n × Bool) ℂ := localLift V
    have hc : Bj = restLift U * Mj * (restLift U)ᴴ :=
      conjugate_pack j V M
    have hgeom := biasedGeom_rest_unitary (p j.succ) hMj hvj
    have hinv : biasedGeom (p j.succ) hBj = biasedGeom (p j.succ) hMj :=
      (biasedGeom_congr _ hBj _ hc).trans hgeom
    have hh := surviving_biased_bound (show 0 < p j.succ by linarith [hp j.succ]) (hp1 j.succ) hBj
    have hb (b : Bool) : doubledBranch Bj b = (R b).submatrix (pack j) (pack j) :=
      branch_pack j B b
    have hmap (b : Bool) : biasedGeom (p j.succ) (doubledBranch_pd hBj b) =
        geomHet (n+1) (D b) j (p j.succ) := by
      exact biasedGeom_congr _ (doubledBranch_pd hBj b)
        ((hR b).submatrix (pack j).injective) (hb b)
    rw [hinv, hmap false, hmap true] at hh
    rw [biased_site_pack_coherence j A]
    exact hh

theorem geomHet_domain (n : ℕ) (A : Density n) (j : Fin n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    geomHet n A j p ∈ Set.Icc 0 (p^p * (1-p)^(1-p)) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    let M := A.1.submatrix (pack j) (pack j)
    have hM : M.PosDef := A.2.1.submatrix (pack j).injective
    have ht : M.trace = 1 := (trace_reindex A.1 (pack j)).trans A.2.2
    exact ⟨(PlatypusGibbsDensity.z_positive (biasedLog_hermitian p M hM)).le,
      biased_gibbs_domain hM ht hp hp1⟩


theorem geomHet_bead_preimage (n : ℕ) (A : Density n) (j : Fin n) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    ∃ x ∈ Set.Icc p 1, beadPower p 1 x = geomHet n A j p := by
  have h := geomHet_domain n A j hp hp1
  have hq := bead_eq_exp_neg_entropy hp hp1
  simp only [beadPower, mul_one] at hq
  rw [hq] at h
  exact bead_preimage hp hp1 h

theorem heterogeneous_physical_tensor_entropy_budget :
    ∀ n (A : Density n) (p : Fin n → ℝ), (∀ j, 1/2 ≤ p j) → (∀ j, p j < 1) →
      ∃ x : Fin n → ℝ, (∀ j, x j ∈ Set.Icc (p j) 1) ∧
        (∀ j, beadPower (p j) 1 (x j) = geomHet n A j (p j)) ∧
        (∑ j, Real.binEntropy (x j)) ≤ entropy n A := by
  intro n
  induction n with
  | zero =>
    intro A p _ _
    refine ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    simpa using entropy_zero A
  | succ n ih =>
    intro A p hp hp1
    obtain ⟨R0,R1,x,hx,hG,hS,hrest⟩ := heterogeneous_tensor_step n A p hp hp1
    let p' : Fin n → ℝ := fun j => p j.succ
    obtain ⟨X0,hX0,hG0,hP0⟩ := ih R0 p' (fun j => hp j.succ) (fun j => hp1 j.succ)
    obtain ⟨X1,hX1,hG1,hP1⟩ := ih R1 p' (fun j => hp j.succ) (fun j => hp1 j.succ)
    choose X hX hGX using fun j => geomHet_bead_preimage (n+1) A j
      (show 0 < p j by linarith [hp j]) (hp1 j)
    refine ⟨X, hX, hGX, ?_⟩
    have hHe : x ≤ X 0 := by
      apply (biasedBead_strictAntiOn (hp 0) (hp1 0)).le_iff_ge (hX 0) hx |>.mp
      rw [hGX]
      simpa only [beadPower, mul_one] using hG
    have hHead : Real.binEntropy (X 0) ≤ Real.binEntropy x :=
      Real.binEntropy_strictAntiOn.antitoneOn
        ⟨by linarith [hx.1, hp 0], hx.2⟩ ⟨by linarith [hHe, hx.1, hp 0], (hX 0).2⟩ hHe
    have hEach (j : Fin n) : Real.binEntropy (X j.succ) ≤
        (Real.binEntropy (X0 j) + Real.binEntropy (X1 j))/2 := by
      apply bead_entropy_jensen_mono (hp j.succ) (hp1 j.succ) (hX0 j) (hX1 j) (hX j.succ)
      rw [hGX, hG0, hG1]
      exact hrest j
    have htail := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hEach j)
    rw [← Finset.sum_div, Finset.sum_add_distrib] at htail
    rw [Fin.sum_univ_succ]
    linarith

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.biasedGeom_reindex_rest
#print axioms HeterogeneousPlatypus.biasedGeom_rest_unitary
#print axioms HeterogeneousPlatypus.surviving_biased_bound
#print axioms HeterogeneousPlatypus.biased_site_pack_coherence

#print axioms HeterogeneousPlatypus.heterogeneous_tensor_step
#print axioms HeterogeneousPlatypus.geomHet_domain
#print axioms HeterogeneousPlatypus.heterogeneous_physical_tensor_entropy_budget
