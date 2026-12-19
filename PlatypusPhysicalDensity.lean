module
public import PlatypusPhysicalSectors

@[expose] public section
namespace PlatypusPhysicalDensity
open Matrix Finset PlatypusChannel PlatypusPhysicalSectors
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def isoMatrix : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ :=
  fun q x => tensorAmp ca q.1 q.2 x

theorem amp_star (b : B) (e : E) (x : A) : star (amp ca b e x) = amp ca b e x := by
  unfold amp ca
  split
  · split <;> simp
  · split <;> simp

omit [DecidableEq ι] in
theorem tensorAmp_star (b : ι → B) (e : ι → E) (x : ι → A) :
    star (tensorAmp ca b e x) = tensorAmp ca b e x := by
  unfold tensorAmp
  change (starRingEnd ℂ) (∏ k, amp ca (b k) (e k) (x k)) = _
  rw [map_prod]
  simp only [starRingEnd_apply, amp_star]

theorem ca_unit : 2*ca^2=1 := by rw [pow_two,ca_sq]; norm_num

theorem iso_gram : (isoMatrix : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ)ᴴ * (isoMatrix : Matrix ((ι → B) × (ι → E)) (ι → A) ℂ) = 1 := by
  ext x y
  change (∑ p : (ι → B) × (ι → E), star (tensorAmp ca p.1 p.2 x) * tensorAmp ca p.1 p.2 y) =
    (if x=y then (1:ℂ) else 0)
  simp only [tensorAmp_star,Fintype.sum_prod_type]
  simp only [tensorAmp,← Finset.prod_mul_distrib]
  have he (b : ι → B) :
      (∑ e : ι → E, ∏ k, amp ca (b k) (e k) (x k) * amp ca (b k) (e k) (y k)) =
        ∏ k, ∑ e : E, amp ca (b k) e (x k) * amp ca (b k) e (y k) := by
    symm
    apply Fintype.prod_sum
  simp_rw [he]
  have he' :
      (∑ b : ι → B, ∏ k, ∑ e : E, amp ca (b k) e (x k) * amp ca (b k) e (y k)) =
        ∏ k, ∑ b : B, ∑ e : E, amp ca b e (x k) * amp ca b e (y k) := by
    symm
    apply Fintype.prod_sum
  rw [he']
  simp_rw [orthogonal_columns ca ca_unit]
  by_cases h : x=y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

noncomputable def fullOutput (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix ((ι → B) × (ι → E)) ((ι → B) × (ι → E)) ℂ :=
  isoMatrix * ρ * isoMatrixᴴ

theorem fullOutput_entry (ρ : Matrix (ι → A) (ι → A) ℂ) (b b' : ι → B) (e e' : ι → E) :
    fullOutput ρ (b,e) (b',e') = dilated ca ρ b b' e e' := by
  unfold fullOutput dilated
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,isoMatrix,tensorAmp_star,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem fullOutput_psd {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    (fullOutput ρ).PosSemidef := hρ.mul_mul_conjTranspose_same isoMatrix

theorem fullOutput_trace (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (fullOutput ρ).trace = ρ.trace := by
  unfold fullOutput
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, iso_gram,one_mul]

theorem receiver_sum (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (receiver ca ρ : Matrix (ι → B) (ι → B) ℂ) =
      ∑ e : ι → E, (fullOutput ρ).submatrix (fun b => (b,e)) (fun b' => (b',e)) := by
  ext b b'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, fullOutput_entry]
  exact (receiver_is_partial_trace ca ρ b b').symm

theorem environment_sum (ρ : Matrix (ι → A) (ι → A) ℂ) :
    (environment ca ρ : Matrix (ι → E) (ι → E) ℂ) =
      ∑ b : ι → B, (fullOutput ρ).submatrix (fun e => (b,e)) (fun e' => (b,e')) := by
  ext e e'
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, fullOutput_entry]
  exact (environment_is_partial_trace ca ρ e e').symm

theorem receiver_psd {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (receiver ca ρ : Matrix (ι → B) (ι → B) ℂ) := by
  rw [receiver_sum]
  exact Matrix.posSemidef_sum _ (fun e _ => (fullOutput_psd hρ).submatrix (fun b => (b,e)))

theorem environment_psd {ρ : Matrix (ι → A) (ι → A) ℂ} (hρ : ρ.PosSemidef) :
    Matrix.PosSemidef (environment ca ρ : Matrix (ι → E) (ι → E) ℂ) := by
  rw [environment_sum]
  exact Matrix.posSemidef_sum _ (fun b _ => (fullOutput_psd hρ).submatrix (fun e => (b,e)))

theorem receiver_trace (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.trace (receiver ca ρ : Matrix (ι → B) (ι → B) ℂ) = ρ.trace := by
  rw [← fullOutput_trace ρ, receiver_sum, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem environment_trace (ρ : Matrix (ι → A) (ι → A) ℂ) :
    Matrix.trace (environment ca ρ : Matrix (ι → E) (ι → E) ℂ) = ρ.trace := by
  rw [← fullOutput_trace ρ, environment_sum, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag,Matrix.submatrix_apply,Fintype.sum_prod_type]

#print axioms receiver_psd
#print axioms environment_trace
end PlatypusPhysicalDensity
