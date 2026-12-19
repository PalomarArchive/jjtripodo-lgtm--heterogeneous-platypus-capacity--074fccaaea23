module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic

@[expose] public section

/-! Standalone exact all-parameter Platypus coherent-information and physical operational capacity statements. -/
namespace AllParameterPlatypus
open Matrix Finset
open scoped ComplexOrder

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


theorem max_coherent_information_nats {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i ∈ Set.Icc (0:ℝ) 1) :
    IsGreatest (Set.range (coherentNats s))
      (∑ i, Real.log (C (max (s i) (1-s i)))) := by
  sorry

theorem regularized_coherent_information (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    regularizedCoherentInformation s = Real.log (C (max s (1-s)))/Real.log 2 := by
  sorry

theorem C_half : C (1/2) = (1+Real.sqrt 5)/2 := by
  sorry

theorem symmetric_regularized_coherent_information :
    regularizedCoherentInformation (1/2) = Real.log ((1+Real.sqrt 5)/2)/Real.log 2 := by
  sorry

theorem operational_capacity (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    operationalCapacityBits s = Real.log (C (max s (1-s)))/Real.log 2 := by
  sorry

theorem operational_equals_regularization (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    operationalCapacityBits s = regularizedCoherentInformation s := by
  sorry

theorem symmetric_operational_capacity :
    operationalCapacityBits (1/2) = Real.log ((1+Real.sqrt 5)/2)/Real.log 2 := by
  sorry

end AllParameterPlatypus
