module
public import PlatypusPhysicalSectors
public import PlatypusThermalWeight

@[expose] public section
namespace PlatypusProductEntropy
open Matrix Finset PlatypusTraceExpVariational PlatypusUnitaryEntropy
open PlatypusDiagonalFunctional PlatypusMatrixLogWeights
open scoped ComplexOrder

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem rd_herm (p : κ → ℝ) : (rd p).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [rd]
  · have h' : j ≠ i := fun e => h e.symm
    simp [rd,h,h']

omit [Fintype ι] [DecidableEq ι] in
theorem diagonal_entropy (p : κ → ℝ) :
    matEntropy (rd_herm p) = -(∑ k, p k * Real.log (p k)) := by
  have hf : rd p = (1 : Matrix κ κ ℂ)*rd p*(1 : Matrix κ κ ℂ)ᴴ := by simp
  have hs := spectral_of_form (rd_herm p) p Real.log hf (by simp) (by simp)
  unfold matEntropy
  rw [hs]
  simp only [Matrix.conjTranspose_one,mul_one,one_mul,rd,Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal,Complex.re_sum,Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Complex.ofReal_mul,Complex.ofReal_re]

omit [DecidableEq ι] [DecidableEq κ] in
noncomputable def productMass (p : κ → ℝ) (x : ι → κ) : ℝ := ∏ i, p (x i)

omit [DecidableEq κ] in
theorem sum_product_weight (p g : κ → ℝ) (hp : ∑ j, p j = 1) (i : ι) :
    (∑ x : ι → κ, productMass p x * g (x i)) = ∑ j, p j * g j := by
  classical
  let q (k : ι) (v : κ) := if k=i then p v*g v else p v
  have hh (x : ι → κ) : productMass p x * g (x i) = ∏ k, q k (x k) := by
    unfold productMass q
    simp_rw [show ∀ (k : ι), (if k=i then p (x k)*g (x k) else p (x k)) =
        p (x k) * (if k=i then g (x k) else 1) by
        intro k; split <;> simp_all]
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  simp_rw [hh]
  rw [← Fintype.prod_sum]
  rw [Finset.prod_eq_single i]
  · simp [q]
  · intro k _ hk
    simp [q,hk,hp]
  · simp

theorem product_diagonal_entropy (p : κ → ℝ) (hp : ∀ i, 0 < p i)
    (hp1 : ∑ i, p i = 1) :
    matEntropy (rd_herm (productMass (ι := ι) p)) =
      (Fintype.card ι : ℝ) * matEntropy (rd_herm p) := by
  rw [diagonal_entropy, diagonal_entropy]
  have hlog (x : ι → κ) : Real.log (productMass p x) = ∑ i, Real.log (p (x i)) := by
    unfold productMass
    exact Real.log_prod (fun i _ => (hp (x i)).ne')
  simp_rw [hlog, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_product_weight p (fun k => Real.log (p k)) hp1,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  ring

#print axioms product_diagonal_entropy
end PlatypusProductEntropy
