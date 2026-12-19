module

import all Mathlib.Analysis.SpecialFunctions.BinaryEntropy

public import PlatypusEntropyShape
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import PlatypusGibbsDensity
public import Mathlib.Analysis.Matrix.PosDef
public import PlatypusGibbsMarginal
public import PlatypusSurvivingBlocks
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import PhysicalMarginalEntropy
public import BiasedPhysicalGibbs
public import PlatypusAnyBasisBudget

@[expose] public section






namespace HeterogeneousPlatypus
open PlatypusEntropyShape

theorem scalar_entropy_transport_coordinate
    {g ell Δ : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2) (hell : 1/2 ≤ ell) (hell1 : ell ≤ 1)
    (hsmall : cost g ≤ Δ) (hlarge : Δ ≤ Real.binEntropy ell) :
    ∃ x : ℝ, 1/2 ≤ x ∧ x < 1 ∧ ell ≤ x ∧
      g = (x*(1-x)) ^ (1/2 : ℝ) ∧ Real.binEntropy x ≤ Δ := by
  have hg0 : 0 ≤ 1-4*g^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hg') (show 0 ≤ g+1/2 by linarith)]
  have hr0 : 0 ≤ rad g := Real.sqrt_nonneg _
  have hsq : rad g ^ 2 = 1-4*g^2 := Real.sq_sqrt hg0
  have hr1 : rad g < 1 := by nlinarith [sq_pos_of_pos hg]
  let x := (1+rad g)/2
  have hx : 1/2 ≤ x := by dsimp [x]; linarith
  have hx1 : x < 1 := by dsimp [x]; linarith
  have hcost : Real.binEntropy x = cost g := by
    unfold cost
    rw [← Real.binEntropy_one_sub x]
    congr 1
    dsimp [x]
    ring
  have hlx : ell ≤ x := by
    by_contra! hn
    have ht := Real.binEntropy_strictAntiOn
      (show x ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hx, hx1.le⟩)
      (show ell ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hell, hell1⟩) hn
    linarith
  refine ⟨x, hx, hx1, hlx, ?_, hcost.le.trans hsmall⟩
  have hxx : x * (1-x) = g^2 := by dsimp [x]; nlinarith only [hsq]
  rw [hxx, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, abs_of_pos hg]

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.scalar_entropy_transport_coordinate








namespace HeterogeneousPlatypus
open Matrix PlatypusMatrixLogWeights PlatypusTraceExpVariational
open PlatypusDiagonalFunctional PlatypusSpectralComposition
open scoped ComplexOrder

theorem qubit_entropy_and_diagonal_cap
    (Q : Matrix Bool Bool ℂ) (hQ : Q.PosDef) (htr : Q.trace = 1) :
    ∃ ell : ℝ, 1/2 ≤ ell ∧ ell ≤ 1 ∧
      matEntropy hQ.isHermitian = Real.binEntropy ell ∧
      ∀ b, (Q b b).re ≤ ell := by
  let e := hQ.isHermitian.eigenvalues
  have hp b : 0 < e b := hQ.eigenvalues_pos b
  have hsum : e true + e false = 1 := by
    have h := congrArg Complex.re (hQ.isHermitian.trace_eq_sum_eigenvalues.symm.trans htr)
    change (∑ b, (e b : ℂ)).re = (1 : ℂ).re at h
    simpa using h
  let ell := max (e true) (e false)
  have he (b : Bool) : e b ≤ ell := by cases b <;> first | exact le_max_right _ _ | exact le_max_left _ _
  have he2 : 1/2 ≤ ell := by linarith [he true, he false]
  have he1 : ell ≤ 1 := max_le (by linarith [hp false]) (by linarith [hp true])
  have hS : matEntropy hQ.isHermitian = Real.binEntropy ell := by
    unfold matEntropy
    rw [trace_spectralMatrix]
    simp only [spectralWeight_self_eq, Fintype.sum_bool]
    change -(Real.log (e true) * e true + Real.log (e false) * e false) = Real.binEntropy ell
    by_cases h : e true ≤ e false
    · rw [show ell = e false from max_eq_right h,
        show e true = 1 - e false by linarith, Real.binEntropy]
      simp only [Real.log_inv]
      ring
    · rw [show ell = e true from max_eq_left (le_of_not_ge h),
        show e false = 1 - e true by linarith, Real.binEntropy]
      simp only [Real.log_inv]
      ring
  refine ⟨ell, he2, he1, hS, ?_⟩
  let U : Matrix Bool Bool ℂ := hQ.isHermitian.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := star_right hQ.isHermitian
  have hEq : U * rd e * Uᴴ = Q := by
    rw [← spectralMatrix_id hQ.isHermitian]
    exact (form_eq hQ.isHermitian id).symm
  have hd : rd (fun b => ell - e b) = (ell : ℂ) • 1 - rd e := by
    ext i j
    by_cases hij : i = j <;> simp [rd, hij]
  have hh := (rd_psd (fun b => sub_nonneg.mpr (he b))).mul_mul_conjTranspose_same U
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, mul_one,
    Matrix.smul_mul, hU, hEq] at hh
  intro b
  have hd := (Complex.nonneg_iff.mp (hh.diag_nonneg (i := b))).1
  simpa using hd

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.qubit_entropy_and_diagonal_cap





namespace HeterogeneousPlatypus
open Matrix PlatypusFrenkelMidpoint PlatypusGibbsDensity PlatypusGibbsMarginal PlatypusHockeyTriangle PlatypusFrenkelEntropy
open PlatypusOneSiteBudget PlatypusTraceExpVariational
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem siteGeom_half_of_density {M : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hM : M.PosDef) (hm : M.trace = 1) : siteGeom hM.isHermitian ≤ 1/2 := by
  let hH := siteLogAvg_herm hM.isHermitian
  let W := gibbs hH
  have hW : W.PosDef := gibbs_pd hH
  have ht : W.trace = 1 := gibbs_trace hH
  have hp := PlatypusGibbsMarginal.gibbs_uniformLift_attain hM.isHermitian
  have hU' : (uniformLift W).PosDef := by
    let B : Matrix ι ι ℂ := ((1/2 : ℝ) : ℂ) • W
    have hb : B.PosDef := hW.smul (Complex.zero_lt_real.mpr (show (0 : ℝ) < 1/2 by norm_num))
    change (blockDiagonal (fun _ : Bool => B)).PosDef
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · exact PlatypusBlockEntropy.block_hermitian _ (fun _ => hb.isHermitian)
    · intro z hz
      have hs : star z ⬝ᵥ (Matrix.blockDiagonal (fun _ : Bool => B) *ᵥ z) =
          ∑ b : Bool, star (fun i => z (i,b)) ⬝ᵥ (B *ᵥ (fun i => z (i,b))) := by
        have hterm (i : ι) (b : Bool) :
            (Matrix.blockDiagonal (fun _ : Bool => B) *ᵥ z : ι × Bool → ℂ) (i,b) =
              (B *ᵥ (fun j : ι => z (j,b)) : ι → ℂ) i := by
          simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]
        simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hterm]
        exact Finset.sum_comm
      rw [hs]
      have hn : ∃ b : Bool, (fun i => z (i,b)) ≠ 0 := by
        by_contra! hp
        apply hz
        ext ⟨i,b⟩
        exact congrFun (hp b) i
      exact Finset.sum_pos' (fun b _ => hb.posSemidef.dotProduct_mulVec_nonneg _) (by
        obtain ⟨b, hb'⟩ := hn
        exact ⟨b, Finset.mem_univ _, hb.dotProduct_mulVec_pos hb'⟩)
  have hut : (uniformLift W).trace = 1 := by
    unfold uniformLift
    rw [Matrix.trace_blockDiagonal]
    simp [Matrix.trace_smul, ht]
  have hn := relEntropy_nonneg hU'.posSemidef hM
  unfold relEntropy at hn
  simp only [hut, hm, Complex.one_re, sub_add_cancel] at hn
  change 0 ≤ entropyDifference (uniformLift W) M (uniformLift_herm hW.isHermitian)
    hM.isHermitian at hn
  change entropyDifference (uniformLift W) M (uniformLift_herm hW.isHermitian)
    hM.isHermitian = -Real.log (siteGeom hM.isHermitian) - Real.log 2 at hp
  rw [hp] at hn
  by_contra! hh
  have hlog := Real.log_lt_log (show (0:ℝ) < 1/2 by norm_num) hh
  rw [one_div, Real.log_inv] at hlog
  linarith
end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.siteGeom_half_of_density










namespace HeterogeneousPlatypus
open Matrix PlatypusOneSiteBudget PlatypusInertiaResolvent PlatypusTraceExpVariational
open PlatypusGibbsDensity PlatypusEntropyShape PlatypusBalancedDensityLocal
open PlatypusLocalBasis PlatypusSiteInvariance PlatypusBalancedLift PlatypusUnitaryEntropy PlatypusPauliBlocks
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem physical_site_budget_preimage
    {M : Matrix (ι × Bool) (ι × Bool) ℂ} (hM : M.PosDef) (hm : M.trace = 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p ≤ 1) :
    ∃ (V : Matrix Bool Bool ℂ), Vᴴ * V = 1 ∧
      let B := (localLift V : Matrix (ι × Bool) (ι × Bool) ℂ) * M * (localLift V)ᴴ
      ∃ hB : B.PosDef, B.trace = 1 ∧ (∀ b, (siteBlocks B b).trace.re = 1/2) ∧
      ∃ x : ℝ, 1/2 ≤ x ∧ x < 1 ∧
        (matExp (biasedLog_hermitian p M hM)).trace.re ≤ x^p*(1-x)^(1-p) ∧
        let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
        Real.binEntropy x ≤ matEntropy hM.isHermitian -
          (matEntropy (hR false) + matEntropy (hR true))/2 := by
  obtain ⟨V, hv, hB, hb, hbranches⟩ := balanced_density_local hM hm
  let U : Matrix (ι × Bool) (ι × Bool) ℂ := localLift V
  let B := U*M*Uᴴ
  change B.PosDef at hB
  change B.trace = 1 at hb
  have hhalf (b : Bool) : (siteBlocks B b).trace.re = 1/2 := by
    have h := congrArg Complex.re (hbranches b).1
    change (siteBlocks B b).trace.re = ((1/2 : ℂ)).re at h
    norm_num at h
    exact h
  have hU : Uᴴ*U = 1 := by dsimp [U]; rw [lift_star, lift_mul, hv, lift_one]
  have hbE := entropy_unitary hM.isHermitian hB.isHermitian hU (mul_eq_one_comm.mp hU)
  have hbG := siteGeom_invariant V hv hM.isHermitian hB.isHermitian
  have hMarg : marginalSite B = V * marginalSite M * Vᴴ := siteMarginal_covariant V M
  have hMargE : matEntropy (marginalSite_posDef B hB).isHermitian =
      matEntropy (marginalSite_posDef M hM).isHermitian := by
    have hvM : (V * marginalSite M * Vᴴ).IsHermitian :=
      conjugate_herm (marginalSite_posDef M hM).isHermitian
    exact (entropy_congr _ hvM hMarg).trans
      (entropy_unitary (marginalSite_posDef M hM).isHermitian hvM hv (mul_eq_one_comm.mp hv))
  let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
  let Δ := matEntropy hM.isHermitian - (matEntropy (hR false) + matEntropy (hR true))/2
  have hsmall := local_entropy_budget hB hb hhalf
  change cost (siteGeom hB.isHermitian) ≤ matEntropy hB.isHermitian - _ at hsmall
  rw [hbE, hbG] at hsmall
  change cost (siteGeom hM.isHermitian) ≤ Δ at hsmall
  have hlarge := entropyDrop_le_marginal B hB hb hhalf
  change matEntropy hB.isHermitian - _ ≤ matEntropy (marginalSite_posDef B hB).isHermitian at hlarge
  rw [hbE, hMargE] at hlarge
  change Δ ≤ matEntropy (marginalSite_posDef M hM).isHermitian at hlarge
  have ht : (marginalSite M).trace = 1 := (marginalSite_trace M).trans hm
  obtain ⟨ell, hell, hell1, hentr, hdiag⟩ := qubit_entropy_and_diagonal_cap
    (marginalSite M) (marginalSite_posDef M hM) ht
  rw [hentr] at hlarge
  obtain ⟨x, hx, hx1, hxe, hG, hcost⟩ := scalar_entropy_transport_coordinate
    (z_positive (siteLogAvg_herm hM.isHermitian)) (siteGeom_half_of_density hM hm)
      hell hell1 hsmall hlarge
  refine ⟨V, hv, hB, hb, hhalf, x, hx, hx1, ?_, hcost⟩
  exact physical_biased_gibbs_bound hp hp1 (by linarith) hx1 M hM hG.le ((hdiag false).trans hxe)


open PlatypusSpectralComposition PlatypusSurvivingBlocks
open PlatypusMatrixLogWeights


omit [Nonempty ι] in
theorem siteLogBlock_hermitian
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) (b : Bool) :
    (siteBlock (spectralMatrix hM.isHermitian Real.log) b).IsHermitian :=
  siteBlocks_hermitian (form_hermitian hM.isHermitian Real.log) b

theorem siteLogBlock_exp_le_born
    (M : Matrix (ι × Bool) (ι × Bool) ℂ) (hM : M.PosDef) (b : Bool) :
    (matExp (siteLogBlock_hermitian M hM b)).trace.re ≤ (opTrace (siteBlock M b)).re := by
  cases b
  · exact gibbs_compressed_trace_le_born M hM
  · let e : ι × Bool ≃ ι × Bool := Equiv.prodCongr (Equiv.refl ι) (Equiv.swap false true)
    let N := M.submatrix e e
    have hN : N.PosDef := hM.submatrix e.injective
    have hv := gibbs_compressed_trace_le_born N hN
    have hL : compressedLog N hN = siteBlock (spectralMatrix hM.isHermitian Real.log) true := by
      unfold compressedLog
      rw [spectral_reindex hM.isHermitian e hN.isHermitian]
      rfl
    have hP : siteBlock N false = siteBlock M true := rfl
    rw [hP] at hv
    have he := traceExp_congr (compressedLog_hermitian N hN)
      (siteLogBlock_hermitian M hM true) hL
    exact (le_of_eq he.symm).trans hv

theorem biased_gibbs_domain
    {M : Matrix (ι × Bool) (ι × Bool) ℂ} (hM : M.PosDef) (hm : M.trace = 1)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (matExp (biasedLog_hermitian p M hM)).trace.re ≤ p^p * (1-p)^(1-p) := by
  let c := (opTrace (siteBlock M false)).re
  let d := (opTrace (siteBlock M true)).re
  have hc : 0 < c := (Complex.pos_iff.mp ((measureSite_posDef M hM).diag_pos (i := false))).1
  have hd : 0 < d := (Complex.pos_iff.mp ((measureSite_posDef M hM).diag_pos (i := true))).1
  have hcd : c+d=1 := by
    have ht := congrArg Complex.re (measureSite_trace M)
    change (measureSite M).trace.re = M.trace.re at ht
    rw [hm] at ht
    simpa [Matrix.trace, Matrix.diag, measureSite, c, d, add_comm] using ht
  let hH := siteLogBlock_hermitian M hM false
  let hK := siteLogBlock_hermitian M hM true
  let hL := (smul_hermitian hH p).add (smul_hermitian hK (1-p))
  have ht := weighted_trace_exp hH hK hp.le hp1.le
  have he := traceExp_congr (biasedLog_hermitian p M hM) hL (biasedLog_eq p M hM)
  rw [he]
  refine ht.trans ((mul_le_mul (Real.rpow_le_rpow (z_positive hH).le
    (siteLogBlock_exp_le_born M hM false) hp.le)
    (Real.rpow_le_rpow (z_positive hK).le (siteLogBlock_exp_le_born M hM true)
      (sub_nonneg.mpr hp1.le)) (Real.rpow_nonneg (z_positive hK).le _)
    (Real.rpow_nonneg hc.le _)).trans ?_)
  have hp' : 0 < 1-p := sub_pos.mpr hp1
  have h := Real.geom_mean_le_arith_mean2_weighted hp.le hp'.le
    (div_nonneg hc.le hp.le) (div_nonneg hd.le hp'.le) (by ring)
  rw [show p * (c/p) + (1-p) * (d/(1-p)) = 1 by
    rw [mul_comm p, div_mul_cancel₀ _ hp.ne', mul_comm (1-p), div_mul_cancel₀ _ hp'.ne', hcd]] at h
  have hden : 0 < p^p * (1-p)^(1-p) :=
    mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hp' _)
  apply (div_le_one₀ hden).mp
  rw [mul_div_mul_comm, ← Real.div_rpow hc.le hp.le, ← Real.div_rpow hd.le hp'.le]
  exact h



theorem physical_biased_local_budget
    {M : Matrix (ι × Bool) (ι × Bool) ℂ} (hM : M.PosDef) (hm : M.trace = 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp1 : p < 1) :
    ∃ (V : Matrix Bool Bool ℂ), Vᴴ * V = 1 ∧
      let B := (localLift V : Matrix (ι × Bool) (ι × Bool) ℂ) * M * (localLift V)ᴴ
      ∃ hB : B.PosDef, B.trace = 1 ∧ (∀ b, (siteBlocks B b).trace.re = 1/2) ∧
      ∃ x : ℝ, p ≤ x ∧ x < 1 ∧
        (matExp (biasedLog_hermitian p M hM)).trace.re ≤ x^p*(1-x)^(1-p) ∧
        let hR := fun b => smul_hermitian (siteBlocks_hermitian hB.isHermitian b) 2
        Real.binEntropy x ≤ matEntropy hM.isHermitian -
          (matEntropy (hR false) + matEntropy (hR true))/2 := by
  obtain ⟨V, hv, hB, htr, hhalf, x, hx, hx1, hG, hS⟩ :=
    physical_site_budget_preimage hM hm hp hp1.le
  refine ⟨V, hv, hB, htr, hhalf, ?_⟩
  by_cases hpx : p ≤ x
  · exact ⟨x, hpx, hx1, hG, hS⟩
  · refine ⟨p, le_rfl, hp1, biased_gibbs_domain hM hm (by linarith) hp1, ?_⟩
    refine (Real.binEntropy_strictAntiOn.antitoneOn
      (show x ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hx, hx1.le⟩)
      (show p ∈ Set.Icc (2⁻¹ : ℝ) 1 from ⟨by simpa only [one_div] using hp, hp1.le⟩)
      (le_of_lt (lt_of_not_ge hpx))).trans hS

end HeterogeneousPlatypus
#print axioms HeterogeneousPlatypus.physical_site_budget_preimage
#print axioms HeterogeneousPlatypus.biased_gibbs_domain

#print axioms HeterogeneousPlatypus.physical_biased_local_budget
