module
public import PlatypusSurvivingBlocks

@[expose] public section
namespace PlatypusTwoSiteTransport
open Matrix PlatypusOneSiteBudget PlatypusPauliBlocks PlatypusSurvivingPinch
open PlatypusSurvivingBlocks PlatypusFixedPinchDPI
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def restZ : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ :=
  blockDiagonal (fun _ : Bool => (zMat : Matrix (ι × Bool) (ι × Bool) ℂ))

omit [Fintype ι] in
theorem restZ_star : (restZ : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ)ᴴ = restZ := by
  unfold restZ
  rw [blockDiagonal_conjTranspose]
  simp only [z_star]

theorem restZ_unitary : (restZ : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ)ᴴ * restZ = 1 := by
  rw [restZ_star]
  unfold restZ
  rw [← blockDiagonal_mul]
  simp only [z_square]
  exact blockDiagonal_one

omit [Fintype ι] in
theorem restZ_swap : (restZ : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ).submatrix
    swapSites swapSites = zMat := by
  ext ⟨⟨i,c⟩,b⟩ ⟨⟨j,d⟩,e⟩
  cases b <;> cases c <;> cases d <;> cases e <;>
    simp [restZ, zMat, swapSites, diagonal_apply, Prod.ext_iff, zSign]

noncomputable def doubledBranch (A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ)
    (c : Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  (2 : ℂ) • siteBlocks (A.submatrix swapSites swapSites) c

omit [Fintype ι] [DecidableEq ι] in
theorem doubledBranch_pd {A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ}
    (hA : A.PosDef) (c : Bool) : (doubledBranch A c).PosDef := by
  have h1 : (A.submatrix swapSites swapSites).PosDef := hA.submatrix swapSites.injective
  have h2 : (siteBlocks (A.submatrix swapSites swapSites) c).PosDef :=
    h1.submatrix (fun _ _ e => congrArg Prod.fst e)
  exact h2.smul (by norm_num : (0 : ℂ) < 2)

noncomputable def restPinch (A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ) :=
  PlatypusFrenkelMidpoint.midpoint A (restZ * A * restZᴴ)

theorem restPinch_eq (A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ) :
    restPinch A = (blockDiagonal (fun c => ((1/2 : ℝ) : ℂ) • doubledBranch A c)).submatrix
      swapSites swapSites := by
  have hP : (restPinch A).submatrix swapSites swapSites =
      blockDiagonal (siteBlocks (A.submatrix swapSites swapSites)) := by
    rw [← zpinch_eq_blocks]
    unfold restPinch PlatypusFrenkelMidpoint.midpoint
    have hc : (restZ * A * restZᴴ).submatrix swapSites swapSites =
        zMat * A.submatrix swapSites swapSites * zMatᴴ := by
      rw [← submatrix_mul_equiv _ _ swapSites swapSites swapSites,
        ← submatrix_mul_equiv _ _ swapSites swapSites swapSites, restZ_star, restZ_swap, z_star]
    change ((↑(1/2 : ℝ) : ℂ) • (A.submatrix swapSites swapSites +
      (restZ * A * restZᴴ).submatrix swapSites swapSites)) = _
    rw [hc]
  have hPa := congrArg (fun M : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ =>
      M.submatrix swapSites swapSites) hP
  have hl : ((restPinch A).submatrix swapSites swapSites).submatrix swapSites swapSites =
      restPinch A := by
    ext ⟨⟨i,c⟩,b⟩ ⟨⟨j,d⟩,e⟩
    rfl
  rw [hl] at hPa
  have hr (c : Bool) : ((1/2 : ℝ) : ℂ) • doubledBranch A c =
      siteBlocks (A.submatrix swapSites swapSites) c := by
    unfold doubledBranch
    rw [smul_smul]
    norm_num
  simpa only [hr] using hPa

theorem surviving_site_bound [Nonempty ι]
    {A : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ} (hA : A.PosDef) :
    siteGeom hA.isHermitian ≤
      (siteGeom (doubledBranch_pd hA false).isHermitian +
       siteGeom (doubledBranch_pd hA true).isHermitian) / 2 := by
  have hi := siteGeom_pinch_rest (zMat : Matrix (ι × Bool) (ι × Bool) ℂ)
    (by rw [z_star,z_square]) hA
  have hP : (restPinch A).IsHermitian := (positive_pinch hA restZ_unitary).isHermitian
  change siteGeom hA.isHermitian ≤ siteGeom hP at hi
  have hB (c : Bool) := doubledBranch_pd hA c
  have he := restPinch_eq A
  have hR : ((blockDiagonal (fun c => ((1/2 : ℝ) : ℂ) • doubledBranch A c)).submatrix
        swapSites swapSites).IsHermitian := he ▸ hP
  have hc {X Y : Matrix ((ι × Bool) × Bool) ((ι × Bool) × Bool) ℂ}
      (hX : X.IsHermitian) (hY : Y.IsHermitian) (h : X = Y) :
      siteGeom hX = siteGeom hY := by subst Y; rfl
  rw [hc hP hR he, geom_balanced_blocks _ hB hR] at hi
  exact hi

#print axioms surviving_site_bound
end PlatypusTwoSiteTransport
