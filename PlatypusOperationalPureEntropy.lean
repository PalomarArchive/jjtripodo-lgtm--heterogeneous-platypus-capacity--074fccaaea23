module

public import PlatypusOperationalReferenceLimit
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-! Rectangular Schmidt entropy identity using characteristic-polynomial
roots. Neither dimension matching nor full rank of either reduction is
required; extra zero roots contribute zero entropy. -/
namespace HeterogeneousPlatypus.OperationalConverse
open Matrix Finset Polynomial
open PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusFrenkelCommonLog
open scoped ComplexOrder
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

noncomputable def entropyRoot (z : ℂ) : ℝ := -(z.re * Real.log z.re)

theorem matEntropy_roots {A : Matrix m m ℂ} (hA : A.IsHermitian) :
    matEntropy hA = (A.charpoly.roots.map entropyRoot).sum := by
  rw [hA.roots_charpoly_eq_eigenvalues,Multiset.map_map]
  unfold matEntropy entropyRoot
  rw [trace_spectralMatrix]
  simp_rw [spectralWeight_self_eq]
  rw [← Finset.sum_neg_distrib]
  change (∑ i, -(Real.log (hA.eigenvalues i) * hA.eigenvalues i)) =
    ∑ i, -(((RCLike.ofReal (hA.eigenvalues i) : ℂ).re) *
      Real.log ((RCLike.ofReal (hA.eigenvalues i) : ℂ).re))
  simp only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re,mul_comm]

theorem pure_gram_entropy_agrees (X : Matrix m n ℂ) :
    matEntropy (posSemidef_self_mul_conjTranspose X).isHermitian =
      matEntropy (posSemidef_conjTranspose_mul_self X).isHermitian := by
  have h := Matrix.charpoly_mul_comm' X Xᴴ
  have hr := congrArg (fun p : ℂ[X] => (p.roots.map entropyRoot).sum) h
  rw [matEntropy_roots,matEntropy_roots]
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    Polynomial.roots_X_pow,Polynomial.roots_X_pow] at hr
  have hz (k : ℕ) : (Multiset.map entropyRoot (k • ({0} : Multiset ℂ))).sum = 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,Multiset.map_add,Multiset.sum_add,ih]; simp [entropyRoot]
  simpa only [Multiset.map_add,Multiset.sum_add,hz,zero_add] using hr

theorem pure_gram_transpose_entropy_agrees (X : Matrix m n ℂ) :
    matEntropy (posSemidef_self_mul_conjTranspose X).isHermitian =
      matEntropy (posSemidef_conjTranspose_mul_self X).isHermitian.transpose := by
  rw [pure_gram_entropy_agrees,matEntropy_roots,matEntropy_roots,Matrix.charpoly_transpose]

#print axioms pure_gram_entropy_agrees
#print axioms pure_gram_transpose_entropy_agrees
end HeterogeneousPlatypus.OperationalConverse
