module
public import PlatypusConcreteBudget

@[expose] public section
namespace PlatypusTensorBudget
open Matrix PlatypusConcreteBudget PlatypusOneSiteBudget PlatypusPauliBlocks
open PlatypusComplementBasis PlatypusTwoSiteTransport PlatypusBalancedLift
open PlatypusAnyBasisBudget PlatypusTraceExpVariational PlatypusBudgetInduction
open PlatypusEntropyShape PlatypusLocalBasis PlatypusBalancedDensityLocal
open PlatypusMatrixLogWeights PlatypusDiagonalFunctional PlatypusUnitaryEntropy
open scoped ComplexOrder

def Density (n : ℕ) := {A : Matrix (Config n) (Config n) ℂ // A.PosDef ∧ A.trace = 1}

noncomputable def entropy (n : ℕ) (A : Density n) := matEntropy A.2.1.isHermitian

noncomputable def geom : ∀ n, Density n → Fin n → ℝ
  | 0, _, j => Fin.elim0 j
  | _n+1, A, j => siteGeom (A.2.1.submatrix (pack j).injective).isHermitian

theorem density_domain (n : ℕ) (A : Density n) (j : Fin n) :
    geom n A j ∈ Set.Icc (0:ℝ) (1/2) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    exact siteGeom_domain (A.2.1.submatrix (pack j).injective)
      ((trace_reindex A.1 (pack j)).trans A.2.2)

theorem entropy_zero (A : Density 0) : 0 ≤ entropy 0 A := by
  let e : Config 0 := fun i => Fin.elim0 i
  have hsub : ∀ (i j : Config 0), i = j := by intro i j; funext k; exact Fin.elim0 k
  have hU : (Finset.univ : Finset (Config 0)) = {e} := by
    ext x
    simp [hsub x e]
  have ht : A.1 e e = 1 := by
    have hsum := congrArg (fun (s : Finset (Config 0)) => ∑ i ∈ s, A.1 i i) hU
    change A.1.trace = _ at hsum
    rw [Finset.sum_singleton] at hsum
    exact hsum.symm.trans A.2.2
  have he : A.1 = 1 := by
    ext i j
    rw [hsub i e, hsub j e, ht]
    simp
  change 0 ≤ matEntropy A.2.1.isHermitian
  let hI : (1 : Matrix (Config 0) (Config 0) ℂ).IsHermitian := Matrix.isHermitian_one
  rw [entropy_congr A.2.1.isHermitian hI he]
  have hform : (1 : Matrix (Config 0) (Config 0) ℂ) =
      1 * rd (fun _ : Config 0 => 1) * (1 : Matrix (Config 0) (Config 0) ℂ)ᴴ := by
    simp [rd, Matrix.diagonal_one]
  have hl := spectral_of_form hI (fun _ => 1) Real.log hform (by simp) (by simp)
  unfold matEntropy
  rw [hl]
  simp [rd]

theorem lift_pack {n : ℕ} (j : Fin (n+1)) (V : Matrix Bool Bool ℂ) :
    (localLift V : Matrix (Config (n+1) × Bool) (Config (n+1) × Bool) ℂ).submatrix
      (twoPack j) (twoPack j) =
      restLift (localLift V : Matrix (Config n × Bool) (Config n × Bool) ℂ) := by
  ext ⟨⟨f,s⟩,t⟩ ⟨⟨g,u⟩,v⟩
  have h : pack j (f,t) = pack j (g,v) ↔ f = g ∧ t = v := by
    rw [(pack j).injective.eq_iff, Prod.mk.injEq]
  cases s <;> cases t <;> cases u <;> cases v <;>
    simp [twoPack, PlatypusSurvivingBlocks.swapSites, restLift, localLift,
      blockDiagonal_apply, h]

theorem conjugate_pack {n : ℕ} (j : Fin (n+1)) (V : Matrix Bool Bool ℂ)
    (M : Matrix (Config (n+1) × Bool) (Config (n+1) × Bool) ℂ) :
    (localLift V * M * (localLift V)ᴴ).submatrix (twoPack j) (twoPack j) =
      restLift (localLift V : Matrix (Config n × Bool) (Config n × Bool) ℂ) *
        M.submatrix (twoPack j) (twoPack j) *
        (restLift (localLift V : Matrix (Config n × Bool) (Config n × Bool) ℂ))ᴴ := by
  rw [← submatrix_mul_equiv _ _ (twoPack j) (twoPack j) (twoPack j),
    ← submatrix_mul_equiv _ _ (twoPack j) (twoPack j) (twoPack j)]
  have h : ((localLift V : Matrix (Config (n+1) × Bool) (Config (n+1) × Bool) ℂ)ᴴ).submatrix
    (twoPack j) (twoPack j) = ((localLift V : Matrix (Config (n+1) × Bool)
      (Config (n+1) × Bool) ℂ).submatrix (twoPack j) (twoPack j))ᴴ := rfl
  rw [h, lift_pack]

theorem branch_pack {n : ℕ} (j : Fin (n+1))
    (B : Matrix (Config (n+1) × Bool) (Config (n+1) × Bool) ℂ) (b : Bool) :
    doubledBranch (B.submatrix (twoPack j) (twoPack j)) b =
      ((2 : ℝ) • branch B b).submatrix (pack j) (pack j) := by
  ext p q
  rcases p with ⟨f,s⟩
  rcases q with ⟨g,t⟩
  change (2 : ℂ) • B (pack j (f,s),b) (pack j (g,t),b) =
    (2 : ℝ) • B (pack j (f,s),b) (pack j (g,t),b)
  rw [Complex.real_smul, smul_eq_mul]
  norm_num

theorem siteGeom_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix (ι × Bool) (ι × Bool) ℂ} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : X = Y) : siteGeom hx = siteGeom hy := by subst Y; rfl

theorem site_pack_coherence {n : ℕ} (j : Fin (n+1)) (A : Density (n+2)) :
    let hM := A.2.1.submatrix (pack 0).injective
    geom (n+2) A j.succ =
      siteGeom ((hM.submatrix (twoPack j).injective).isHermitian) := by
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
  change siteGeom hP.isHermitian = siteGeom (hM.submatrix (twoPack j).injective).isHermitian
  rw [← siteGeom_congr hPe.isHermitian _ he]
  exact (siteGeom_reindex_rest (pack (0 : Fin (n+1))) hP.isHermitian hPe.isHermitian).symm

theorem tensor_step (n : ℕ) (A : Density (n+1)) :
    ∃ R0 R1 : Density n,
      cost (geom (n+1) A 0) ≤ entropy (n+1) A - (entropy n R0 + entropy n R1) / 2 ∧
      ∀ j : Fin n, geom (n+1) A j.succ ≤ (geom n R0 j + geom n R1 j)/2 := by
  let M := A.1.submatrix (pack 0) (pack 0)
  have hM : M.PosDef := A.2.1.submatrix (pack 0).injective
  have hTr : M.trace = 1 := (trace_reindex A.1 (pack 0)).trans A.2.2
  obtain ⟨V,hV,R,hR,hRt,hRb,hs⟩ := any_basis_budget hM hTr
  let D (b : Bool) : Density n := ⟨R b,hR b,hRt b⟩
  refine ⟨D false,D true,?_,?_⟩
  · change cost (siteGeom hM.isHermitian) ≤ matEntropy A.2.1.isHermitian -
        (matEntropy (hR false).isHermitian + matEntropy (hR true).isHermitian)/2
    rw [← entropy_reindex A.2.1.isHermitian (pack 0) hM.isHermitian]
    exact hs
  cases n with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    intro j
    let E := twoPack j
    let B := localLift V * M * (localLift V)ᴴ
    have hU : (localLift V : Matrix (Config (n+1) × Bool) (Config (n+1) × Bool) ℂ)ᴴ *
        localLift V = 1 := by rw [lift_star,lift_mul,hV,lift_one]
    have hB : B.PosDef := conjugate_pd hM hU (mul_eq_one_comm.mp hU)
    let Mj := M.submatrix E E
    let Bj := B.submatrix E E
    have hMj : Mj.PosDef := hM.submatrix E.injective
    have hBj : Bj.PosDef := hB.submatrix E.injective
    have hvj : (localLift V : Matrix (Config n × Bool) (Config n × Bool) ℂ)ᴴ *
        localLift V = 1 := by rw [lift_star,lift_mul,hV,lift_one]
    have hc : Bj = restLift (localLift V) * Mj * (restLift (localLift V))ᴴ :=
      conjugate_pack j V M
    have hgeom := siteGeom_complement_unitary hMj.isHermitian hvj
    have hinv : siteGeom hBj.isHermitian = siteGeom hMj.isHermitian :=
      (siteGeom_congr hBj.isHermitian _ hc).trans hgeom
    have hh := surviving_site_bound hBj
    have hb (b : Bool) : doubledBranch Bj b = (R b).submatrix (pack j) (pack j) := by
      rw [hRb b]
      exact branch_pack j B b
    have hmap (b : Bool) : siteGeom (doubledBranch_pd hBj b).isHermitian =
        geom (n+1) (D b) j := by
      exact siteGeom_congr (doubledBranch_pd hBj b).isHermitian
        ((hR b).submatrix (pack j).injective).isHermitian (hb b)
    rw [hinv, hmap false, hmap true] at hh
    rw [site_pack_coherence j A]
    exact hh

theorem tensor_entropy_budget (n : ℕ) (A : Density n) :
    (∑ j, cost (geom n A j)) ≤ entropy n A :=
  iterate entropy geom entropy_zero density_domain tensor_step n A

#print axioms tensor_entropy_budget
end PlatypusTensorBudget
