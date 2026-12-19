module


public import PhysicalHeterogeneousTensorEntropy
public import PlatypusSectorErase
public import PlatypusThermalWeight
public import PlatypusSectorBudget
public import PlatypusSchattenEndpoint
public import PlatBiasedOptimizer
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HeterogeneousPlatypus
open Matrix Finset PlatypusSectorAverage PlatypusSectorErase
open PlatypusInertiaResolvent PlatypusPauliBlocks
open scoped ComplexOrder
variable {ι : Type*} [DecidableEq ι]

noncomputable def spinProb (p : ι → ℝ) (i : ι) (b : Bool) : ℂ :=
  ((if b then 1-p i else p i : ℝ) : ℂ)

noncomputable def spinMass (p : ι → ℝ) {S : Finset ι} (f : Spin S) : ℂ :=
  ∏ i : {i // i ∈ S}, spinProb p i.1 (f i)

theorem spinMass_split (p : ι → ℝ) {S T : Finset ι} (hST : S ⊆ T)
    (a : Spin S) (b : Spin (T \ S)) :
    spinMass p (amalgam a b) = spinMass p a * spinMass p b := by
  let f : ι → ℂ := fun i => if hi : i ∈ T then spinProb p i (amalgam a b ⟨i,hi⟩) else 1
  have hT : spinMass p (amalgam a b) = ∏ i ∈ T, f i := by
    rw [← Finset.prod_coe_sort T f]
    unfold spinMass
    apply Finset.prod_congr rfl
    intro i _
    simp [f,i.2]
  have hS : spinMass p a = ∏ i ∈ S, f i := by
    rw [← Finset.prod_coe_sort S f]
    unfold spinMass
    apply Finset.prod_congr rfl
    intro i _
    rw [show f i.1 = spinProb p i.1 (amalgam a b ⟨i.1, hST i.2⟩) by simp [f,hST i.2],
      amalgam_left _ _ i.2 (hST i.2)]
  have hD : spinMass p b = ∏ i ∈ T \ S, f i := by
    rw [← Finset.prod_coe_sort (T \ S) f]
    unfold spinMass
    apply Finset.prod_congr rfl
    intro i _
    have hi := Finset.mem_sdiff.mp i.2
    rw [show f i.1 = spinProb p i.1 (amalgam a b ⟨i.1, hi.1⟩) by simp [f,hi.1],
      amalgam_right _ _ i.2]
  rw [hT,hS,hD,mul_comm,Finset.prod_sdiff hST]

omit [DecidableEq ι] in
theorem spinMass_reSpin (p : ι → ℝ) {S T : Finset ι} (h : S = T) (f : Spin S) :
    spinMass p (reSpin h f) = spinMass p f := by subst T; rfl

theorem spinMass_joinOutside (p : ι → ℝ) {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U)
    (b : Spin (T \ S)) (c : Spin (U \ T)) :
    spinMass p (joinOutside hST hTU (b,c)) = spinMass p b * spinMass p c := by
  unfold joinOutside
  change spinMass p (amalgam b (reSpin (diff_chain hST hTU) c)) = _
  rw [spinMass_split, spinMass_reSpin]
  exact fun i hi => Finset.mem_sdiff.mpr ⟨hTU (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩

noncomputable def biasedSectorAverage (p : ι → ℝ) {S U : Finset ι} (H : Matrix (Spin U) (Spin U) ℂ) :
    Matrix (Spin S) (Spin S) ℂ :=
  fun a b => ∑ c : Spin (U \ S), spinMass p c * H (amalgam a c) (amalgam b c)

omit [DecidableEq ι] in
theorem spinMass_star (p : ι → ℝ) {S : Finset ι} (f : Spin S) :
    star (spinMass p f) = spinMass p f := by
  simp [spinMass, spinProb, star_prod]

theorem biasedSectorAverage_herm (p : ι → ℝ) {S U : Finset ι}
    {H : Matrix (Spin U) (Spin U) ℂ} (hH : H.IsHermitian) :
    (biasedSectorAverage p (S := S) H).IsHermitian := by
  ext a b
  change star (∑ c : Spin (U \ S), spinMass p c * H (amalgam b c) (amalgam a c)) = _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [star_mul, spinMass_star, hH.apply, mul_comm]

theorem biasedSectorAverage_tower (p : ι → ℝ) {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U)
    (H : Matrix (Spin U) (Spin U) ℂ) :
    biasedSectorAverage p (S := S) (biasedSectorAverage p (S := T) H) = biasedSectorAverage p H := by
  ext a b
  let f (u : Spin (T \ S) × Spin (U \ T)) := spinMass p u.1 *
    (spinMass p u.2 * H (amalgam (amalgam a u.1) u.2) (amalgam (amalgam b u.1) u.2))
  let g (c : Spin (U \ S)) := spinMass p c * H (amalgam a c) (amalgam b c)
  unfold biasedSectorAverage
  simp_rw [Finset.mul_sum]
  change (∑ i : Spin (T \ S), ∑ c : Spin (U \ T), f (i,c)) = ∑ c, g c
  rw [← Fintype.sum_prod_type f]
  apply Fintype.sum_equiv (joinOutside hST hTU) f g
  rintro ⟨u,v⟩
  dsimp only [f,g]
  rw [spinMass_joinOutside, joinOutside_coherent hST hTU, joinOutside_coherent hST hTU, mul_assoc]

noncomputable def biasedSiteAverage (p : ℝ) (M : Matrix (ι × Bool) (ι × Bool) ℂ) : Matrix ι ι ℂ :=
  (p : ℂ) • siteBlocks M false + ((1-p : ℝ) : ℂ) • siteBlocks M true

omit [DecidableEq ι] in
theorem biasedSiteAverage_herm (p : ℝ) {M : Matrix (ι × Bool) (ι × Bool) ℂ} (hM : M.IsHermitian) :
    (biasedSiteAverage p M).IsHermitian :=
  (smul_hermitian (siteBlocks_hermitian hM false) _).add
    (smul_hermitian (siteBlocks_hermitian hM true) _)

theorem biasedSectorAverage_erase (p : ι → ℝ) {S : Finset ι} {i : ι} (hi : i ∈ S)
    (H : Matrix (Spin S) (Spin S) ℂ) :
    biasedSectorAverage p (S := S.erase i) H =
      biasedSiteAverage (p i) (H.submatrix (packErase hi) (packErase hi)) := by
  ext a b
  let g (c : Spin (S \ S.erase i)) := spinMass p c * H (amalgam a c) (amalgam b c)
  have ht (b : Bool) : spinMass p (eraseBit hi b) = spinProb p i b := by
    unfold eraseBit
    rw [Equiv.trans_apply,spinMass_reSpin]
    change (∏ j : {j // j ∈ ({i} : Finset ι)}, spinProb p j.1 b) = _
    rw [Finset.prod_coe_sort ({i} : Finset ι) (fun j => spinProb p j b), Finset.prod_singleton]
  change ∑ c, g c = _
  rw [← Fintype.sum_equiv (eraseBit hi) (fun b => g (eraseBit hi b)) g (fun _ => rfl), Fintype.sum_bool]
  dsimp only [g]
  rw [ht true, ht false]
  simp [biasedSiteAverage, siteBlocks, packErase, splitSpin, spinProb, Matrix.smul_apply, smul_eq_mul, add_comm]

theorem biasedSectorAverage_remove (p : ι → ℝ) {S U : Finset ι} (hSU : S ⊆ U)
    {i : ι} (hi : i ∈ S) (H : Matrix (Spin U) (Spin U) ℂ) :
    biasedSectorAverage p (S := S.erase i) H =
      biasedSiteAverage (p i) ((biasedSectorAverage p (S := S) H).submatrix (packErase hi) (packErase hi)) := by
  rw [← biasedSectorAverage_tower p (Finset.erase_subset i S) hSU, biasedSectorAverage_erase p hi]


open PlatypusThermalSite PlatypusThermalWeight PlatypusGibbsDensity
open PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusOneSiteBudget

omit [DecidableEq ι] in
theorem biasedSiteAverage_shift (p : ℝ)
    (A : Matrix (ι × Bool) (ι × Bool) ℂ) [DecidableEq ι] (c d : ℝ) :
    biasedSiteAverage p ((c : ℂ) • A + (d : ℂ) • (1 : Matrix (ι × Bool) (ι × Bool) ℂ)) =
      (c : ℂ) • biasedSiteAverage p A + (d : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext i j
  by_cases h : i=j <;>
    simp [biasedSiteAverage, siteBlocks, Matrix.smul_apply, smul_eq_mul, Prod.ext_iff, h] <;> ring

section LocalThermal
variable [Fintype ι] [Nonempty ι]

theorem biased_gibbs_geom_ratio (p : ℝ) {H : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    let B := smul_hermitian hH (1/r)
    let A := smul_hermitian (biasedSiteAverage_herm p hH) (1/r)
    biasedGeom p (gibbs_pd B) = (matExp A).trace.re / (matExp B).trace.re := by
  dsimp only
  let B := smul_hermitian hH (1/r)
  let A := smul_hermitian (biasedSiteAverage_herm p hH) (1/r)
  let σ := gibbs B
  have hσ := gibbs_pd B
  let d := -Real.log (matExp B).trace.re
  have hD : (((1/r : ℝ) : ℂ) • biasedSiteAverage p H + (d : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    A.add (smul_hermitian Matrix.isHermitian_one d)
  have hEq : biasedLog p σ hσ = ((1/r : ℝ) : ℂ) • biasedSiteAverage p H + (d : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [biasedLog_eq]
    change biasedSiteAverage p (spectralMatrix hσ.isHermitian Real.log) = _
    rw [gibbs_log]
    change biasedSiteAverage p (((1/r : ℝ) : ℂ) • H - (Real.log (matExp B).trace.re : ℂ) • 1) = _
    rw [sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg]
    exact biasedSiteAverage_shift p _ _ _
  change (matExp (biasedLog_hermitian p σ hσ)).trace.re = _
  rw [traceExp_congr (biasedLog_hermitian p σ hσ) hD hEq, real_traceExp_shift A d hD]
  unfold d
  rw [Real.exp_neg, Real.exp_log (z_positive B)]
  change (matExp B).trace.re⁻¹ * (matExp A).trace.re = (matExp A).trace.re / (matExp B).trace.re
  exact mul_comm _ _

theorem biased_gibbs_softTop (p : ℝ) {H : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    thermalWeight hH r * (biasedGeom p (gibbs_pd (smul_hermitian hH (1/r))))^r =
      thermalWeight (biasedSiteAverage_herm p hH) r := by
  let B := smul_hermitian hH (1/r)
  let A := smul_hermitian (biasedSiteAverage_herm p hH) (1/r)
  change ((matExp B).trace.re)^r * (biasedGeom p (gibbs_pd B))^r = ((matExp A).trace.re)^r
  rw [biased_gibbs_geom_ratio p hH r, ← Real.mul_rpow (z_positive B).le
    (div_nonneg (z_positive A).le (z_positive B).le)]
  congr 1
  field_simp [(z_positive B).ne']


end LocalThermal

theorem biasedSectorAverage_full (p : ι → ℝ) {U : Finset ι} (H : Matrix (Spin U) (Spin U) ℂ) :
    biasedSectorAverage p (S := U) H = H := by
  ext a b
  let q : Spin (U \ U) := fun _ => false
  have hsub (c : Spin (U \ U)) : c = q := by
    funext i
    exact (by simpa using i.2 : False).elim
  have hu : (Finset.univ : Finset (Spin (U \ U))) = {q} := by
    ext c
    simp [hsub c]
  have hmass : spinMass p q = 1 := by
    let _ : IsEmpty {i // i ∈ U \ U} := ⟨fun i => (by simpa using i.2 : False).elim⟩
    simp only [spinMass, Finset.univ_eq_empty, Finset.prod_empty]
  have ha (c : Spin U) : amalgam c q = c := by
    funext i
    exact amalgam_left _ _ i.2 i.2
  unfold biasedSectorAverage
  rw [hu,Finset.sum_singleton,hmass,ha,ha,one_mul]

noncomputable def sectorWeightHet (p : ι → ℝ) {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) :=
  thermalWeight (biasedSectorAverage_herm p (S := S) hH) r

noncomputable def sectorGibbsHet (p : ι → ℝ) {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) : Matrix (Spin S) (Spin S) ℂ :=
  gibbs (smul_hermitian (biasedSectorAverage_herm p (S := S) hH) (1/r))

theorem sectorGibbsHet_pd (p : ι → ℝ) {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) : (sectorGibbsHet p hH S r).PosDef := gibbs_pd _

noncomputable def sectorGeomHet (p : ι → ℝ) {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) (r : ℝ) (i : {i // i ∈ S}) :=
  biasedGeom (p i.1) ((sectorGibbsHet_pd p hH S r).submatrix (packErase i.2).injective)

theorem sectorWeightHet_pair (p : ι → ℝ) {U S : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (hs : S ⊆ U) (i : {i // i ∈ S}) (r : ℝ) :
    sectorWeightHet p hH (S.erase i.1) r =
      sectorWeightHet p hH S r * (sectorGeomHet p hH S r i)^r := by
  let V := biasedSectorAverage p (S := S) H
  have hV : V.IsHermitian := biasedSectorAverage_herm p hH
  let e := packErase i.2
  let Z := V.submatrix e e
  have hZ : Z.IsHermitian := hV.submatrix e
  let A := smul_hermitian hV (1/r)
  let B := smul_hermitian hZ (1/r)
  have hG : gibbs B = (gibbs A).submatrix e e := gibbs_reindex A e B
  have h₂ := biased_gibbs_softTop (p i.1) hZ r
  have hS : biasedSectorAverage p (S := S.erase i.1) H = biasedSiteAverage (p i.1) Z :=
    biasedSectorAverage_remove p hs i.2 H
  have hw {X Y : Matrix (Spin (S.erase i.1)) (Spin (S.erase i.1)) ℂ}
      (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : X = Y) :
      thermalWeight hx r = thermalWeight hy r := by subst Y; rfl
  have hg : biasedGeom (p i.1) (gibbs_pd B) = sectorGeomHet p hH S r i :=
    biasedGeom_congr _ (gibbs_pd B) _ hG
  rw [hg, thermalWeight_reindex hV e hZ,
      ← hw (biasedSectorAverage_herm p (S := S.erase i.1) hH) (biasedSiteAverage_herm (p i.1) hZ) hS] at h₂
  exact h₂.symm

theorem sectorHet_time_derivative (p : ι → ℝ) {U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) (S : Finset ι) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => sectorWeightHet p hH S (1-t))
      (-sectorWeightHet p hH S (1-t) * matEntropy (sectorGibbsHet_pd p hH S (1-t)).isHermitian) t :=
  thermalWeight_time_derivative (biasedSectorAverage_herm p hH) ht


open PlatypusSectorBudget PlatypusTensorBudget PlatypusConcreteBudget
open PlatypusSchattenEndpoint PlatypusThermalDerivative
open Filter Set
open scoped Topology

noncomputable def geomOnHet (p : ℝ) {S : Finset ι} {A : Matrix (Spin S) (Spin S) ℂ}
    (hA : A.PosDef) (i : {i // i ∈ S}) :=
  biasedGeom p (hA.submatrix (packErase i.2).injective)

theorem geomOnHet_config (p : ℝ) {S : Finset ι} {n : ℕ} (e : Fin (n+1) ≃ {i // i ∈ S})
    {A : Matrix (Spin S) (Spin S) ℂ} (hA : A.PosDef) (htr : A.trace = 1)
    (j : Fin (n+1)) :
    let M := A.submatrix (spinRename e) (spinRename e)
    let D : Density (n+1) := ⟨M, hA.submatrix (spinRename e).injective,
      (trace_reindex A (spinRename e)).trans htr⟩
    geomHet (n+1) D j p = geomOnHet p hA (e j) := by
  dsimp only
  let f := (spinRename (eraseIndex e j)).prodCongr (Equiv.refl Bool)
  let B := A.submatrix (packErase (e j).2) (packErase (e j).2)
  have hB := hA.submatrix (packErase (e j).2).injective
  have he : ((A.submatrix (spinRename e) (spinRename e)).submatrix (pack j) (pack j)) =
      B.submatrix f f := by
    ext ⟨x,b⟩ ⟨y,c⟩
    change A (spinRename e (pack j (x,b))) (spinRename e (pack j (y,c))) =
      A (packErase (e j).2 (spinRename (eraseIndex e j) x,b))
        (packErase (e j).2 (spinRename (eraseIndex e j) y,c))
    rw [spin_pack_agree,spin_pack_agree]
  change biasedGeom p _ = biasedGeom p hB
  rw [biasedGeom_congr p _ (hB.submatrix f.injective) he]
  exact biasedGeom_reindex_rest p (spinRename (eraseIndex e j)) hB

theorem sectorEntropyHet_budget (p : ι → ℝ) {S : Finset ι} {A : Matrix (Spin S) (Spin S) ℂ}
    (hA : A.PosDef) (htr : A.trace = 1) (hp : ∀ i, 1/2 ≤ p i) (hp1 : ∀ i, p i < 1) :
    ∃ X : {i // i ∈ S} → ℝ, (∀ i, X i ∈ Icc (p i.1) 1) ∧
      (∀ i, beadPower (p i.1) 1 (X i) = geomOnHet (p i.1) hA i) ∧
      (∑ i, Real.binEntropy (X i)) ≤ matEntropy hA.isHermitian := by
  let n := Fintype.card {i // i ∈ S}
  let e : Fin n ≃ {i // i ∈ S} := (Fintype.equivFin _).symm
  let M := A.submatrix (spinRename e) (spinRename e)
  let D : Density n := ⟨M, hA.submatrix (spinRename e).injective,
    (trace_reindex A (spinRename e)).trans htr⟩
  obtain ⟨x,hx,hG,hcost⟩ := heterogeneous_physical_tensor_entropy_budget n D
    (fun j => p (e j).1) (fun _ => hp _) (fun _ => hp1 _)
  let X (i : {i // i ∈ S}) := x (e.symm i)
  have he' (m : ℕ) (f : Fin m ≃ {i // i ∈ S}) (j : Fin m) :
      let D' : Density m := ⟨A.submatrix (spinRename f) (spinRename f),
        hA.submatrix (spinRename f).injective, (trace_reindex A (spinRename f)).trans htr⟩
      geomHet m D' j (p (f j).1) = geomOnHet (p (f j).1) hA (f j) := by
    cases m with
    | zero => exact Fin.elim0 j
    | succ m => exact geomOnHet_config _ f hA htr j
  have he (j : Fin n) : geomHet n D j (p (e j).1) = geomOnHet (p (e j).1) hA (e j) := he' n e j
  have hEnt : entropy n D = matEntropy hA.isHermitian := entropy_reindex hA.isHermitian (spinRename e) _
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i
    simpa only [X, e.apply_symm_apply] using hx (e.symm i)
  · intro i
    simpa only [X, e.apply_symm_apply] using (hG (e.symm i)).trans (he (e.symm i))
  · have hs : (∑ j : Fin n, Real.binEntropy (x j)) = ∑ i, Real.binEntropy (X i) := by
      apply Fintype.sum_equiv e
      intro j
      simp [X]
    simpa only [hs,hEnt] using hcost

noncomputable def maxEigHet {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues

theorem thermalWeightHet_endpoint {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {A : Matrix κ κ ℂ} (hA : A.IsHermitian) :
    Tendsto (thermalWeight hA) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (maxEigHet hA))) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  change maxEigHet hA = hA.eigenvalues i at hi
  have hh (j : κ) : hA.eigenvalues j ≤ hA.eigenvalues i := by
    rw [← hi]
    exact Finset.le_sup' hA.eigenvalues (Finset.mem_univ j)
  rw [hi]
  have h := softTop_right_limit hA.eigenvalues i hh
  have he : thermalWeight hA = softTop hA.eigenvalues := by
    funext r
    unfold thermalWeight softTop
    rw [scaled_exp_trace]
    rfl
  rwa [he]

theorem sectorHet_right (p : ι → ℝ) {S U : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) :
    Tendsto (fun t => sectorWeightHet p hH S (1-t)) (𝓝[<] (1:ℝ))
      (𝓝 (Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH)))) := by
  have h₁ : Tendsto (fun t : ℝ => 1-t) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun t : ℝ => 1-t) 1 := by fun_prop
      simpa using h.tendsto.mono_left (show 𝓝[<] (1:ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    · have h : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Iio (1:ℝ) := self_mem_nhdsWithin
      exact h.mono (fun t ht => show 0 < 1-t from sub_pos.mpr (show t < 1 from ht))
  exact (thermalWeightHet_endpoint (biasedSectorAverage_herm p hH)).comp h₁

theorem sectorHet_zero (p : ι → ℝ) {U S : Finset ι} {H : Matrix (Spin U) (Spin U) ℂ}
    (hH : H.IsHermitian) :
    Tendsto (fun t => sectorWeightHet p hH S (1-t)) (𝓝[>] (0:ℝ))
      (𝓝 ((matExp (biasedSectorAverage_herm p (S := S) hH)).trace.re)) := by
  let hS := biasedSectorAverage_herm p (S := S) hH
  have he : (fun t => sectorWeightHet p hH S (1-t)) =
      fun t => Real.exp ((1-t)*Real.log (z hS.eigenvalues (1-t))) := by
    funext t
    exact thermalWeight_eq_exp hS _
  have hz : ContinuousAt (fun t : ℝ => z hS.eigenvalues (1-t)) 0 := by
    unfold z
    exact tendsto_finsetSum _ (fun i _ =>
      (show ContinuousAt (fun t : ℝ => Real.exp (hS.eigenvalues i / (1-t))) 0 by
        fun_prop (disch := norm_num)).tendsto)
  have hzpos : 0 < z hS.eigenvalues (1 - 0) := z_pos _ _
  have hlog := hz.log hzpos.ne'
  have hcont : ContinuousAt (fun t : ℝ => Real.exp ((1-t)*Real.log (z hS.eigenvalues (1-t)))) 0 := by
    fun_prop
  rw [he]
  have h := hcont.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  simp only [sub_zero, one_mul, Real.exp_log (z_pos _ _)] at h
  unfold z at h
  unfold matExp
  rw [spectral_trace, Complex.re_sum]
  simpa only [div_one, Complex.ofReal_re, z, hS] using h


theorem heterogeneous_weighted_matrix_tensor_bound [Fintype ι]
    (p d : ι → ℝ) {H : Matrix (Spin (Finset.univ : Finset ι)) (Spin Finset.univ) ℂ}
    (hH : H.IsHermitian) (hp : ∀ i, p i ∈ Set.Ico (1/2) 1) (hd : ∀ i, 0 < d i) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ Ioo (p i) 1) ∧
      (∀ i u, u ∈ Icc (0:ℝ) 1 →
        u+d i*beadPower (p i) 1 u ≤ x i+d i*beadPower (p i) 1 (x i)) ∧
      (∑ S : Finset ι, (∏ i ∈ Finset.univ \ S,d i) *
        Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH))) ≤
        (matExp hH).trace.re * ∏ i, (x i+d i*beadPower (p i) 1 (x i)) := by
  let T (S : Finset ι) (t : ℝ) := sectorWeightHet p hH S (1-t)
  let E (S : Finset ι) (t : ℝ) := matEntropy (sectorGibbsHet_pd p hH S (1-t)).isHermitian
  let G (S : Finset ι) (i : ι) (t : ℝ) :=
    if hi : i ∈ S then sectorGeomHet p hH S (1-t) ⟨i,hi⟩ else 0
  let T₀ (S : Finset ι) := (matExp (biasedSectorAverage_herm p (S := S) hH)).trace.re
  let T₁ (S : Finset ι) := Real.exp (maxEigHet (biasedSectorAverage_herm p (S := S) hH))
  have hn (S : Finset ι) (t : ℝ) : (sectorGibbsHet p hH S (1-t)).trace = 1 := gibbs_trace _
  have hBudget (S : Finset ι) (t : ℝ) := sectorEntropyHet_budget p
    (sectorGibbsHet_pd p hH S (1-t)) (hn S t) (fun i => (hp i).1) (fun i => (hp i).2)
  choose Xₛ hXₛ hGₛ hEₛ using hBudget
  let X (S : Finset ι) (i : ι) (t : ℝ) := if hi : i ∈ S then Xₛ S t ⟨i,hi⟩ else 0
  have hET (S : Finset ι) (t : ℝ) : (∑ i ∈ S, Real.binEntropy (X S i t)) ≤ E S t := by
    have hsum : (∑ i : {i // i ∈ S}, Real.binEntropy (Xₛ S t i)) =
        ∑ i ∈ S, Real.binEntropy (X S i t) := by
      rw [← Finset.sum_coe_sort S (fun i => Real.binEntropy (X S i t))]
      apply Finset.sum_congr rfl
      intro i _
      simp only [X, dite_eq_left i.2]
    exact hsum.ge.trans (hEₛ S t)
  have hf : T₀ Finset.univ = (matExp hH).trace.re :=
    traceExp_congr _ hH (biasedSectorAverage_full p H)
  obtain ⟨x,hx,hopt,hineq⟩ := prescribed_biased_scalar_tensor_bound p d T E G X T₀ T₁ hp hd
    (fun _ ht S => sectorHet_time_derivative p hH S ht.2)
    (fun _ _ S => (thermalWeight_pos (biasedSectorAverage_herm p (S := S) hH) _).le)
    (fun t _ S i hi => by
      simp only [G, dite_eq_left hi]
      exact sectorWeightHet_pair p hH (Finset.subset_univ S) ⟨i,hi⟩ (1-t))
    (fun t _ S => hET S t)
    (fun t _ S i hi => by simp only [X, dite_eq_left hi]; exact hXₛ S t ⟨i,hi⟩)
    (fun t _ S i hi => by simp only [X, G, dite_eq_left hi]; exact hGₛ S t ⟨i,hi⟩)
    (fun _ => sectorHet_zero p hH) (fun _ => sectorHet_right p hH)
  rw [hf] at hineq
  exact ⟨x,hx,hopt,hineq⟩

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.biasedSectorAverage_tower
#print axioms HeterogeneousPlatypus.biasedSectorAverage_remove

#print axioms HeterogeneousPlatypus.biased_gibbs_geom_ratio
#print axioms HeterogeneousPlatypus.biased_gibbs_softTop

#print axioms HeterogeneousPlatypus.biasedSectorAverage_full
#print axioms HeterogeneousPlatypus.sectorWeightHet_pair
#print axioms HeterogeneousPlatypus.sectorHet_time_derivative

#print axioms HeterogeneousPlatypus.sectorEntropyHet_budget
#print axioms HeterogeneousPlatypus.sectorHet_right
#print axioms HeterogeneousPlatypus.sectorHet_zero

#print axioms HeterogeneousPlatypus.heterogeneous_weighted_matrix_tensor_bound
