module
public import PlatypusSectorBudget
public import PlatypusThermalWeight

@[expose] public section
namespace PlatypusSectorThermal
open Matrix Finset PlatypusSectorAverage PlatypusSectorErase PlatypusSectorBudget
open PlatypusOneSiteBudget PlatypusThermalWeight PlatypusThermalSite
open PlatypusInertiaResolvent PlatypusGibbsDensity PlatypusTraceExpVariational
open PlatypusEntropyShape
open scoped ComplexOrder
variable {ι : Type*} [DecidableEq ι]

noncomputable def sectorWeight {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) :=
  thermalWeight (sectorAverage_herm (S := S) hH) r

noncomputable def sectorGibbs {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) : Matrix (Spin S) (Spin S) ℂ :=
  gibbs (smul_hermitian (sectorAverage_herm (S := S) hH) (1/r))

theorem sectorGibbs_pd {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) :
    (sectorGibbs hH S r).PosDef := gibbs_pd _

noncomputable def sectorGeom {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) (i : {i // i ∈ S}) :=
  geomOn (sectorGibbs_pd hH S r) i

theorem sector_budget {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) :
    (∑ i : {i // i ∈ S}, cost (sectorGeom hH S r i)) ≤
      matEntropy (sectorGibbs_pd hH S r).isHermitian :=
  sector_entropy_budget (sectorGibbs_pd hH S r) (gibbs_trace _)

theorem sector_time_derivative {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => sectorWeight hH S (1-t))
      (-sectorWeight hH S (1-t) * matEntropy (sectorGibbs_pd hH S (1-t)).isHermitian) t :=
  thermalWeight_time_derivative (sectorAverage_herm hH) ht

theorem weight_pair {U S : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (hs : S ⊆ U) (i : {i // i ∈ S}) (r : ℝ) :
    sectorWeight hH (S.erase i.1) r =
      sectorWeight hH S r * (sectorGeom hH S r i)^r := by
  let V := sectorAverage (S := S) H
  have hV : V.IsHermitian := sectorAverage_herm hH
  let e := packErase i.2
  let Z := V.submatrix e e
  have hZ : Z.IsHermitian := hV.submatrix e
  let A := smul_hermitian hV (1/r)
  let B := smul_hermitian hZ (1/r)
  have hG : gibbs B = (gibbs A).submatrix e e := gibbs_reindex A e B
  have h₂ := gibbs_softTop_site hZ r
  have hS : sectorAverage (S := S.erase i.1) H = siteAverage Z :=
    sectorAverage_remove hs i.2 H
  have hw {X Y : Matrix (Spin (S.erase i.1)) (Spin (S.erase i.1)) ℂ}
      (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : X = Y) :
      thermalWeight hx r = thermalWeight hy r := by subst Y; rfl
  have hg : siteGeom (gibbs_pd B).isHermitian = sectorGeom hH S r i :=
    PlatypusTensorBudget.siteGeom_congr (gibbs_pd B).isHermitian _ hG
  dsimp only at h₂
  change thermalWeight hZ r * (siteGeom (gibbs_pd B).isHermitian)^r =
    thermalWeight (siteAverage_herm hZ) r at h₂
  rw [hg, thermalWeight_reindex hV e hZ,
    ← hw (sectorAverage_herm (S := S.erase i.1) hH) (siteAverage_herm hZ) hS] at h₂
  exact h₂.symm

#print axioms weight_pair
end PlatypusSectorThermal
