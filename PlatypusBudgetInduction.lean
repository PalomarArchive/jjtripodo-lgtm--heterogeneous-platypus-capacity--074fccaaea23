module
public import PlatypusOneSiteBudget

@[expose] public section
namespace PlatypusBudgetInduction
open PlatypusEntropyShape Set Finset

theorem cost_midpoint_bound {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2))
    (hy : y ∈ Icc (0:ℝ) (1/2)) (hz : z ∈ Icc (0:ℝ) (1/2))
    (h : z ≤ (x+y)/2) : cost z ≤ (cost x+cost y)/2 := by
  have hmid : (x+y)/2 ∈ Icc (0:ℝ) (1/2) := by
    exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  refine (cost_monotone hz hmid h).trans ?_
  have hJ := cost_convex.2 hx hy (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (1:ℝ)/2+1/2=1 by norm_num)
  simp only [smul_eq_mul] at hJ
  have hl : (1:ℝ)/2*x + 1/2*y = (x+y)/2 := by ring
  have hr : (1:ℝ)/2*cost x + 1/2*cost y = (cost x+cost y)/2 := by ring
  rwa [hl,hr] at hJ

/-- Iterates the exact one-site and surviving-site estimates, without
requiring a single choice of measurement basis for all recursively reached states. -/
theorem iterate {State : ℕ → Type*} (S : ∀ n, State n → ℝ)
    (G : ∀ n, State n → Fin n → ℝ)
    (h0 : ∀ ρ, 0 ≤ S 0 ρ)
    (hd : ∀ n ρ j, G n ρ j ∈ Icc (0:ℝ) (1/2))
    (split : ∀ n (ρ : State (n+1)), ∃ σ τ : State n,
      cost (G (n+1) ρ 0) ≤ S (n+1) ρ-(S n σ+S n τ)/2 ∧
      ∀ j : Fin n, G (n+1) ρ j.succ ≤ (G n σ j + G n τ j)/2) :
    ∀ n (ρ : State n), (∑ j, cost (G n ρ j)) ≤ S n ρ := by
  intro n
  induction n with
  | zero =>
    intro ρ
    simpa only [Finset.univ_eq_empty,Finset.sum_empty] using h0 ρ
  | succ n ih =>
    intro ρ
    obtain ⟨σ,τ,hs,hr⟩ := split n ρ
    rw [Fin.sum_univ_succ]
    have h := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) =>
      cost_midpoint_bound (hd n σ j) (hd n τ j) (hd (n+1) ρ j.succ) (hr j))
    rw [← Finset.sum_div,Finset.sum_add_distrib] at h
    linarith [ih σ,ih τ]

#print axioms iterate
end PlatypusBudgetInduction
