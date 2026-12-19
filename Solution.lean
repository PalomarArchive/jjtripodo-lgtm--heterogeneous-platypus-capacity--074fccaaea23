module

public import PhysicalBiasedClosedMaximum
public import PhysicalBiasedOperationalCapacity

@[expose] public section

/-! Standalone exact all-parameter Platypus coherent-information and physical operational capacity statements. -/
namespace AllParameterPlatypus
open Matrix Finset
open scoped ComplexOrder
open HeterogeneousPlatypus PlatypusTraceExpVariational PlatypusMatrixLogWeights PlatypusGibbsDensity

abbrev Input (n : ℕ) := Fin n → Fin 3
abbrev Receive (n : ℕ) := Fin n → Fin 3
abbrev Environment (n : ℕ) := Fin n → Fin 2
abbrev Density (n : ℕ) :=
  {ρ : Matrix (Input n) (Input n) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

noncomputable def amplitude (s : ℝ) (b : Fin 3) (e : Fin 2) (x : Fin 3) : ℂ :=
  if x = 0 then
    if b = 0 ∧ e = 0 then (Real.sqrt s : ℂ)
    else if b = 1 ∧ e = 1 then (Real.sqrt (1-s) : ℂ) else 0
  else if b = 2 ∧ ((x = 1 ∧ e = 0) ∨ (x = 2 ∧ e = 1)) then 1 else 0

noncomputable def tensorIsometry {n : ℕ} (s : Fin n → ℝ) :
    Matrix (Receive n × Environment n) (Input n) ℂ :=
  fun z x => ∏ i, amplitude (s i) (z.1 i) (z.2 i) (x i)

noncomputable def dilated {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n × Environment n) (Receive n × Environment n) ℂ :=
  tensorIsometry s * ρ * (tensorIsometry s)ᴴ

noncomputable def outputB {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Receive n) (Receive n) ℂ :=
  ∑ e : Environment n, (dilated s ρ).submatrix (fun b => (b,e)) (fun b => (b,e))

noncomputable def outputE {n : ℕ} (s : Fin n → ℝ) (ρ : Matrix (Input n) (Input n) ℂ) :
    Matrix (Environment n) (Environment n) ℂ :=
  ∑ b : Receive n, (dilated s ρ).submatrix (fun e => (b,e)) (fun e => (b,e))

noncomputable def entropy {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then -(∑ i, h.eigenvalues i * Real.log (h.eigenvalues i)) else 0

noncomputable def coherentNats {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) : ℝ :=
  entropy (outputB s ρ.val) - entropy (outputE s ρ.val)

noncomputable def coherentBits {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) : ℝ :=
  coherentNats s ρ / Real.log 2

noncomputable def q (s : ℝ) (n : ℕ) : ℝ :=
  sSup (Set.range (coherentBits (fun _ : Fin n => s)))

noncomputable def regularizedCoherentInformation (s : ℝ) : ℝ :=
  sSup (Set.range (fun n : ℕ => q s (n+1) / ((n : ℝ)+1)))

noncomputable def C (p : ℝ) : ℝ :=
  sSup ((fun x : ℝ => x+Real.exp (Real.binEntropy p)*(x^p*(1-x)^(1-p))) '' Set.Icc (1/2:ℝ) 1)

open Filter
open scoped Topology Kronecker

noncomputable def bellCodePredecoder {n : ℕ} {K G : Type}
    [Fintype K] [Fintype G] (s : Fin n → ℝ)
    (L : G → Matrix (Input n) K ℂ) : Matrix (K × Receive n) (K × Receive n) ℂ :=
  ((Fintype.card K : ℂ)⁻¹) • ∑ a, (
    let W : Matrix (K × Receive n) (Environment n) ℂ :=
      fun rb e => (tensorIsometry s * L a) (rb.2,e) rb.1
    W * Wᴴ)

noncomputable def bellCodeEffect {K : Type} [Fintype K] [DecidableEq K] :
    Matrix (K×K) (K×K) ℂ :=
  fun a b => if a.1=a.2 ∧ b.1=b.2 then (Fintype.card K : ℂ)⁻¹ else 0

noncomputable def bellCodeFidelity {n : ℕ} {K G J : Type}
    [Fintype K] [Fintype G] [Fintype J] [DecidableEq K] (s : ℝ)
    (L : G → Matrix (Input n) K ℂ) (D : J → Matrix K (Receive n) ℂ) : ℝ :=
  ((∑ a,
    let W := (1 : Matrix K K ℂ) ⊗ₖ D a
    W * bellCodePredecoder (fun _ : Fin n => s) L * Wᴴ) * bellCodeEffect).trace.re

def physicalCodeBlock (s : ℝ) (n : ℕ) (r ε : ℝ) : Prop :=
  ∃ K G J : Type, ∃ fK : Fintype K, ∃ fG : Fintype G, ∃ fJ : Fintype J,
  ∃ dK : DecidableEq K, ∃ neK : Nonempty K,
  letI := fK; letI := fG; letI := fJ; letI := dK; letI := neK
  ∃ (L : G → Matrix (Input n) K ℂ) (D : J → Matrix K (Receive n) ℂ),
    (∑ a,(L a)ᴴ*L a)=1 ∧ (∑ a,(D a)ᴴ*D a)=1 ∧
    r ≤ Real.log (Fintype.card K : ℝ)/(n:ℝ) ∧
    1-ε ≤ bellCodeFidelity s L D

def operationalAchievableNats (s r : ℝ) : Prop :=
  ∃ ε : ℕ→ℝ, Tendsto ε atTop (nhds 0) ∧ ∀ a > 0,
    ∀ᶠ n in atTop, ε n ∈ Set.Icc (0:ℝ) (1/2) ∧ physicalCodeBlock s n (r-a) (ε n)

noncomputable def operationalCapacityBits (s : ℝ) : ℝ :=
  sSup {r | operationalAchievableNats s (r*Real.log 2)}


theorem C_eq_scalarCapacityValue (p : ℝ) : C p = scalarCapacityValue p := by
  unfold C scalarCapacityValue biasedObjective beadPower
  simp only [mul_one]

theorem normalizeBias_eq_max {n : ℕ} (s : Fin n → ℝ) (i : Fin n) :
    normalizeBiasHet s i = max (s i) (1-s i) := by
  unfold normalizeBiasHet paramFlipHet
  by_cases h : s i < 1/2
  · simp only [h, decide_true, ite_true]
    exact (max_eq_right (by linarith)).symm
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    have hh := le_of_not_gt h
    exact (max_eq_left (by linarith)).symm

theorem entropy_eq_matEntropy {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℂ} (hM : M.IsHermitian) : entropy M = matEntropy hM := by
  unfold entropy matEntropy
  rw [dite_eq_left hM]
  have he : M * spectralMatrix hM Real.log = spectralMatrix hM (fun x => x * Real.log x) := by
    calc
      _ = spectralMatrix hM id * spectralMatrix hM Real.log := by rw [spectralMatrix_id]
      _ = _ := spectralMatrix_mul hM id Real.log
  rw [he,spectral_trace,Complex.re_sum]
  rfl

theorem coherentNats_eq_native {n : ℕ} (s : Fin n → ℝ) (ρ : Density n) :
    coherentNats s ρ = biasedCoherentNatsOnDensity s ρ := by
  unfold coherentNats biasedCoherentNatsOnDensity biasedCoherentNats
  have hB : outputB s ρ.val = (receiverHet s ρ.val : Matrix (Receive n) (Receive n) ℂ) :=
    (receiver_sumHet s ρ.val).symm
  have hE : outputE s ρ.val = (environmentHet s ρ.val : Matrix (Environment n) (Environment n) ℂ) :=
    (environment_sumHet s ρ.val).symm
  rw [hB,hE]
  exact congrArg₂ (fun b e : ℝ => b-e)
    (entropy_eq_matEntropy (receiver_psdHet s ρ.2.1).isHermitian)
    (entropy_eq_matEntropy (environment_psdHet s ρ.2.1).isHermitian)

theorem max_coherent_information_nats {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (coherentNats s))
      (∑ i, Real.log (C (max (s i) (1-s i)))) := by
  have h := weighted_physical_coherent_nats_maximum_all_closed s hs
  simp_rw [normalizeBias_eq_max, ← C_eq_scalarCapacityValue] at h
  have he : coherentNats s = biasedCoherentNatsOnDensity s := funext (coherentNats_eq_native s)
  rwa [he]

theorem regularized_coherent_information (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    regularizedCoherentInformation s = Real.log (C (max s (1-s)))/Real.log 2 := by
  have hq (n : ℕ) : q s n = homogeneousBiasedQ s n := by
    unfold q homogeneousBiasedQ
    suffices h : coherentBits (fun _ : Fin n => s) = biasedCoherentBitsOnDensity (fun _ : Fin n => s)
      by rw [h]; rfl
    funext ρ
    unfold coherentBits biasedCoherentBitsOnDensity
    rw [coherentNats_eq_native]
  unfold regularizedCoherentInformation
  simp_rw [hq]
  change homogeneousBiasedRegularizedBits s = _
  rw [homogeneous_biased_regularized_bits_closed s hs, C_eq_scalarCapacityValue]
  by_cases h : s < 1/2
  · rw [ite_eq_left h,max_eq_right (by linarith)]
  · have hh := le_of_not_gt h
    rw [ite_eq_right h,max_eq_left (by linarith)]

theorem C_half : C (1/2) = (1+Real.sqrt 5)/2 := by
  let φ : ℝ := (1+Real.sqrt 5)/2
  let x0 : ℝ := (φ+2)/5
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ Real.sqrt (5:ℝ) := Real.sqrt_nonneg _
  have hr1 : 1 < Real.sqrt (5:ℝ) := by nlinarith
  have hr3 : Real.sqrt (5:ℝ) < 3 := by nlinarith
  have hφ : 1 < φ := by dsimp [φ]; linarith
  have hφ2 : φ^2 = φ+1 := by
    dsimp [φ]
    nlinarith only [hs]
  have hx0 : x0 ∈ Set.Icc (1/2:ℝ) 1 := by
    dsimp [x0,φ]
    constructor <;> linarith
  let f (x : ℝ) := x+Real.exp (Real.binEntropy (1/2:ℝ))*(x^((1/2:ℝ))*(1-x)^((1:ℝ)-1/2))
  have hf (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) 1) :
      f x = x+2*Real.sqrt (x*(1-x)) := by
    have hh : (1/2:ℝ) = 2⁻¹ := by norm_num
    unfold f
    rw [hh,Real.binEntropy_two_inv,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [show (1:ℝ)-2⁻¹ = 2⁻¹ by norm_num, show (2:ℝ)⁻¹ = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul ((by norm_num : (0:ℝ) ≤ 1/2).trans hx.1)]
  have hsquares (x : ℝ) : (φ-x)^2 - 4*x*(1-x) = 5*(x-x0)^2 := by
    dsimp [x0]
    nlinarith only [hφ2]
  have hG (x : ℝ) (hx : x ∈ Set.Icc (1/2:ℝ) 1) : f x ≤ φ := by
    rw [hf x hx]
    have hY := Real.sq_sqrt (mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hx.1) (sub_nonneg.mpr hx.2))
    have hYr := Real.sqrt_nonneg (x*(1-x))
    have hR := hφ.le.trans' hx.2
    have hSq := hsquares x
    nlinarith only [hY,hR,hYr,hSq,sq_nonneg (x-x0)]
  have hAt : f x0 = φ := by
    rw [hf x0 hx0]
    have hY := Real.sq_sqrt (mul_nonneg ((by norm_num : (0:ℝ)≤1/2).trans hx0.1) (sub_nonneg.mpr hx0.2))
    have hYr := Real.sqrt_nonneg (x0*(1-x0))
    have hR := hφ.le.trans' hx0.2
    have hSq := hsquares x0
    simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at hSq
    nlinarith only [hY,hR,hYr,hSq]
  exact (show IsGreatest (f '' Set.Icc (1/2:ℝ) 1) φ from
    ⟨⟨x0,hx0,hAt⟩, by rintro _ ⟨x,hx,rfl⟩; exact hG x hx⟩).csSup_eq

theorem symmetric_regularized_coherent_information :
    regularizedCoherentInformation (1/2) = Real.log ((1+Real.sqrt 5)/2)/Real.log 2 := by
  rw [regularized_coherent_information (1/2) (by norm_num), show max (1/2:ℝ) (1-1/2) = 1/2 by norm_num,C_half]

#print axioms C_half
#print axioms symmetric_regularized_coherent_information

#print axioms max_coherent_information_nats
#print axioms regularized_coherent_information
theorem operational_capacity (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    operationalCapacityBits s = Real.log (C (max s (1-s)))/Real.log 2 := by
  change nativePlatypusOperationalBits s = _
  rw [C_eq_scalarCapacityValue]
  exact all_parameter_platypus_operational_capacity hs

theorem operational_equals_regularization (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    operationalCapacityBits s = regularizedCoherentInformation s := by
  rw [operational_capacity s hs, regularized_coherent_information s hs]

theorem symmetric_operational_capacity :
    operationalCapacityBits (1/2) = Real.log ((1+Real.sqrt 5)/2)/Real.log 2 := by
  rw [operational_equals_regularization (1/2) (by norm_num), symmetric_regularized_coherent_information]

end AllParameterPlatypus
