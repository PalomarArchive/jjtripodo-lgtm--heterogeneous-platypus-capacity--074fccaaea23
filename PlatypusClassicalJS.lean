module
public import PlatypusDiagonalFunctional
public import PlatypusEntropyJensenFinite

@[expose] public section
namespace PlatypusClassicalJS
open Matrix Finset Set MeasureTheory
open PlatypusDiagonalFunctional PlatypusFrenkelMidpoint PlatypusFrenkelEntropy
open PlatypusMidpointProfile PlatypusInertiaResolvent PlatypusSymmetricEntropyIntegral
open PlatypusEntropyJensen PlatypusEntropyShape
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem rd_midpoint (p q : ι → ℝ) :
    midpoint (rd p) (rd q) = rd (fun i => (p i+q i)/2) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [PlatypusFrenkelMidpoint.midpoint,rd,Complex.ofReal_add,div_eq_mul_inv,mul_comm]
  · simp [PlatypusFrenkelMidpoint.midpoint,rd,Matrix.diagonal_apply_ne _ hij]

def cf (p q : ι → ℝ) (t : ℝ) : ℝ := ∑ i, max 0 (p i-t*q i)

theorem rd_profile {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (t : ℝ) :
    profile (rd_psd hp).isHermitian (rd_psd hq).isHermitian t = cf p q t := by
  have he : rd p - (t:ℂ) • rd q = rd (fun i => p i-t*q i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [rd,Complex.ofReal_sub,Complex.ofReal_mul]
    · simp [rd,Matrix.diagonal_apply_ne _ hij]
  unfold profile cf
  let h := (rd_psd hp).isHermitian.sub (smul_hermitian (rd_psd hq).isHermitian t)
  let h' : (rd (fun i => p i-t*q i)).IsHermitian := he ▸ h
  have hs : (⟨_,h⟩ : { M : Matrix ι ι ℂ // M.IsHermitian }) = ⟨_,h'⟩ := Subtype.ext he
  have hval := congrArg (fun (x : { M : Matrix ι ι ℂ // M.IsHermitian }) =>
    PlatypusHockeyScaling.positiveTrace x.2) hs
  change PlatypusHockeyScaling.positiveTrace h = PlatypusHockeyScaling.positiveTrace h' at hval
  exact hval.trans (positiveTrace_diagonal _ h')

theorem rd_relative (p q : ι → ℝ) (hp : (rd p).IsHermitian) (hq : (rd q).IsHermitian) :
    entropyDifference (rd p) (rd q) hp hq = ∑ i, p i * (Real.log (p i)-Real.log (q i)) := by
  unfold entropyDifference
  rw [spectral_diagonal p hp, spectral_diagonal q hq, rd_trace_mul,rd_trace_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => (mul_sub _ _ _).symm)

noncomputable def atom (p q : ℝ) : ℝ :=
    (p*(Real.log p-Real.log ((p+q)/2))+q*(Real.log q-Real.log ((p+q)/2)))/2

theorem classical_integral {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hP : ∑ i, p i = 1) (hQ : ∑ i, q i = 1) :
    ∫ t in Ioi (0:ℝ), jsKernel (cf p q) t = ∑ i, atom (p i) (q i) := by
  have hPt : (rd p).trace = 1 := by rw [rd_trace, ← Complex.ofReal_sum,hP]; norm_num
  have hQt : (rd q).trace = 1 := by rw [rd_trace, ← Complex.ofReal_sum,hQ]; norm_num
  have h := midpoint_js_entropy (rd_psd hp) (rd_psd hq) hPt hQt
  dsimp only at h
  have hc : profile (rd_psd hp).isHermitian (rd_psd hq).isHermitian = cf p q :=
    funext (rd_profile hp hq)
  rw [hc] at h
  rw [← h]
  have hrel (r : ι → ℝ) (hr : (rd r).IsHermitian)
      (hM : (midpoint (rd p) (rd q)).IsHermitian) :
      entropyDifference (rd r) (midpoint (rd p) (rd q)) hr hM =
        ∑ i, r i*(Real.log (r i)-Real.log ((p i+q i)/2)) := by
    let hM' : (rd (fun i => (p i+q i)/2)).IsHermitian := rd_midpoint p q ▸ hM
    have hs : (⟨_,hM⟩ : { M : Matrix ι ι ℂ // M.IsHermitian }) = ⟨_,hM'⟩ :=
      Subtype.ext (rd_midpoint p q)
    have hval := congrArg (fun (x : { M : Matrix ι ι ℂ // M.IsHermitian }) =>
      entropyDifference (rd r) x.1 hr x.2) hs
    change entropyDifference (rd r) _ hr hM = entropyDifference (rd r) _ hr hM' at hval
    exact hval.trans (rd_relative r _ hr hM')
  rw [hrel, hrel, ← Finset.sum_add_distrib]
  unfold atom
  rw [Finset.sum_div]

#print axioms classical_integral
end PlatypusClassicalJS
