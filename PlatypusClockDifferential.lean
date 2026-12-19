module
public import PlatypusScalarClock

@[expose] public section
namespace PlatypusClockDifferential
open PlatypusScalarClock PlatypusPowerTangent PlatypusEntropyShape Set

noncomputable def Y (a t : ℝ) := a/(1-t)
noncomputable def L (a t : ℝ) := Real.exp (a+(1-t)*Real.log (1+u (Y a t)))
noncomputable def D (a t : ℝ) := L a t * zz (Y a t) / zz a
noncomputable def W (a t : ℝ) := D a t-L a t
noncomputable def rate (a t : ℝ) := 4*(Y a t)*(ĝ (Y a t))^2/((1-t)*zz (Y a t))
noncomputable def C (a t : ℝ) := -cost (ĝ (Y a t)) + rate a t
noncomputable def dW (a t : ℝ) := C a t * D a t + cost (ĝ (Y a t)) * L a t

theorem Y_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (Y a) (Y a t / (1-t)) t := by
  have hp : 0 < 1-t := by linarith
  have hd := (hasDerivAt_const t a).div
    ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)) hp.ne'
  convert hd using 1
  · rfl
  · change (a/(1-t))/(1-t) = (0*(1-t)-a*(0-1))/(1-t)^2
    field_simp [hp.ne']
    ring

theorem uY_derivative (a : ℝ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => u (Y a t)) ((-2*Y a t/(1-t))*u (Y a t)) t := by
  have h := ((Y_derivative a ht).const_mul (-2)).exp
  convert h using 1
  · rfl
  · unfold u
    ring

theorem L_derivative {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    HasDerivAt (L a) (-cost (ĝ (Y a t)) * L a t) t := by
  have hp : 0 < 1-t := by linarith
  have hy : 0 < Y a t := div_pos ha hp
  have hplus : 0 < 1+u (Y a t) := by linarith [u_pos (Y a t)]
  have h := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul
    (((uY_derivative a ht).const_add 1).log hplus.ne')).const_add a
  have he := h.exp
  convert he using 1
  · rfl
  · unfold L
    rw [clock_cost hy]
    change -(Real.log (1+u (Y a t)) + 2*Y a t*u (Y a t)/(1+u (Y a t))) * _ =
      Real.exp (a+(1-t)*Real.log (1+u (Y a t))) *
        ((0-1)*Real.log (1+u (Y a t)) + (1-t)*((-2*Y a t/(1-t))*u (Y a t)/(1+u (Y a t))))
    field_simp [hp.ne']
    ring

theorem zzY_derivative {a : ℝ} (_ha : 0 < a) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun t => zz (Y a t)) (4*(Y a t)*(ĝ (Y a t))^2/(1-t)) t := by
  have hp : 0 < 1-t := by linarith
  have hplus : 0 < 1+u (Y a t) := by linarith [u_pos (Y a t)]
  have h := ((uY_derivative a ht).const_sub 1).div
    ((uY_derivative a ht).const_add 1) hplus.ne'
  convert h using 1
  · rfl
  · unfold ĝ
    field_simp [hp.ne',hplus.ne']
    rw [uu]
    ring

theorem D_derivative {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    HasDerivAt (D a) (C a t * D a t) t := by
  have hp : 0 < 1-t := by linarith
  have hz := (clock_geometry (div_pos ha hp)).2.1
  have hV := ((L_derivative ha ht).mul (zzY_derivative ha ht)).div_const (zz a)
  convert hV using 1
  · rfl
  · have hz' : zz (Y a t) ≠ 0 := hz.ne'
    unfold C rate D
    field_simp [hp.ne',hz',(clock_geometry ha).2.1.ne']

theorem W_derivative {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t < 1) :
    HasDerivAt (W a) (dW a t) t := by
  have h := (D_derivative ha ht).sub (L_derivative ha ht)
  convert h using 1
  · rfl
  · unfold dW
    ring

theorem L_mul_pow (a t : ℝ) (ht : t < 1) :
    L a t * (ĝ (Y a t))^(1-t) = 1 := by
  have hp : 0 < 1-t := by linarith
  have hug : 0 < ĝ (Y a t) := div_pos (Real.exp_pos _) (by linarith [u_pos (Y a t)])
  have hplus : 0 < 1+u (Y a t) := by linarith [u_pos (Y a t)]
  unfold L
  rw [Real.rpow_def_of_pos hug, ← Real.exp_add]
  have he : a+(1-t)*Real.log (1+u (Y a t)) + Real.log (ĝ (Y a t))*(1-t) = 0 := by
    unfold ĝ
    rw [Real.log_div (Real.exp_pos _).ne' hplus.ne',Real.log_exp]
    unfold Y
    field_simp [hp.ne']
    ring
  rw [he,Real.exp_zero]

theorem clock_tangent {a t x : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) (1/2)) :
    (dW a t - C a t * W a t)*x^(1-t)-cost x ≤ C a t := by
  have hp : 0 < 1-t := by linarith [ht.2]
  let g := ĝ (Y a t)
  have hd := clock_geometry (div_pos ha hp)
  have hg : g ∈ Ioo (0:ℝ) (1/2) := hd.1
  have hz := hd.2.1
  have hL : L a t * g ^ (1-t) = 1 := L_mul_pow a t ht.2
  have hw : dW a t - C a t * W a t = L a t * rate a t := by unfold dW W C; ring
  have hcoef : L a t * rate a t = PlatypusEntropyShape.slope g / ((1-t)*g^((1-t)-1)) := by
    have hs : PlatypusEntropyShape.slope g = 4*g*(Y a t)/zz (Y a t) :=
      clock_slope (div_pos ha hp)
    have hr : rate a t = PlatypusEntropyShape.slope g * g / (1-t) := by
      rw [hs]
      unfold rate
      change 4*Y a t*g^2/((1-t)*zz (Y a t)) = 4*g*Y a t/zz (Y a t)*g/(1-t)
      have hv : zz (Y a t) ≠ 0 := hz.ne'
      field_simp [hp.ne',hv]
    rw [hr, Real.rpow_sub_one hg.1.ne']
    have hm : 0 < g^(1-t) := Real.rpow_pos_of_pos hg.1 _
    field_simp [hp.ne',hg.1.ne',hm.ne']
    linear_combination (PlatypusEntropyShape.slope g) * hL
  have hz' : (L a t * rate a t)*g^(1-t)-cost g = C a t := by
    rw [mul_right_comm, hL,one_mul]
    unfold C
    change _ - cost g = -cost g + _
    ring
  rw [hw, hcoef]
  have ht' : 1-t ≤ 1 := by linarith [ht.1]
  have h := scalar_composed_tangent hx hg hp ht'
  dsimp only at h
  rw [← hcoef,hz'] at h
  rwa [← hcoef]

theorem D_pos {a t : ℝ} (ha : 0 < a) (ht : t < 1) : 0 < D a t := by
  unfold D
  have hp : 0 < 1-t := by linarith
  exact div_pos (mul_pos (Real.exp_pos _) (clock_geometry (div_pos ha hp)).2.1)
    (clock_geometry ha).2.1

theorem W_nonneg {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ W a t := by
  have hp : 0 < 1-t := by linarith [ht.2]
  have hy : a ≤ Y a t := by
    unfold Y
    rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg ha.le ht.1.le]
  have hu : u (Y a t) ≤ u a := Real.exp_le_exp.mpr (by linarith)
  have hzz : zz a ≤ zz (Y a t) := by
    unfold zz
    have h1 : 0 < 1+u a := by linarith [u_pos a]
    have h2 : 0 < 1+u (Y a t) := by linarith [u_pos (Y a t)]
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  unfold W D
  have hz := (clock_geometry ha).2.1
  rw [sub_nonneg,le_div_iff₀ hz]
  exact mul_le_mul_of_nonneg_left hzz (Real.exp_pos _).le

#print axioms clock_tangent
#print axioms W_derivative
end PlatypusClockDifferential
