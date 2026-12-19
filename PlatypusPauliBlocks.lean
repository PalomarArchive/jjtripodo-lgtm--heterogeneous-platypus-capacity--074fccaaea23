module
public import PlatypusBlockEntropy

@[expose] public section
namespace PlatypusPauliBlocks
open Matrix Finset
open PlatypusFrenkelMidpoint PlatypusInertiaResolvent PlatypusBlockEntropy PlatypusTraceExpVariational
open PlatypusUnitaryEntropy
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def flip (i : ι × Bool) := (i.1,!i.2)
omit [Fintype ι] [DecidableEq ι] in
theorem flip_inv (i : ι × Bool) : flip (flip i) = i := by cases i; simp [flip]

def xMat : Matrix (ι × Bool) (ι × Bool) ℂ := fun i j => if flip i = j then 1 else 0
def zSign (i : ι × Bool) : ℂ := if i.2 then -1 else 1
def zMat : Matrix (ι × Bool) (ι × Bool) ℂ := diagonal zSign

theorem x_left (A : Matrix (ι × Bool) (ι × Bool) ℂ) (i j : ι × Bool) :
    ((xMat : Matrix (ι × Bool) (ι × Bool) ℂ)*A) i j = A (flip i) j := by
  rw [Matrix.mul_apply]
  simp [xMat,ite_mul]

theorem x_right (A : Matrix (ι × Bool) (ι × Bool) ℂ) (i j : ι × Bool) :
    (A*(xMat : Matrix (ι × Bool) (ι × Bool) ℂ)) i j = A i (flip j) := by
  rw [Matrix.mul_apply]
  have he (k : ι × Bool) : (flip k = j) = (k = flip j) := propext
    ⟨fun h => by rw [← h,flip_inv],fun h => by rw [h,flip_inv]⟩
  simp [xMat,mul_ite,he]

omit [Fintype ι] in
theorem x_star : (xMat : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ = xMat := by
  ext i j
  have he : flip j = i ↔ flip i = j :=
    ⟨fun h => by rw [← h,flip_inv],fun h => by rw [← h,flip_inv]⟩
  simp [conjTranspose_apply,xMat,he,apply_ite]

theorem x_square : (xMat : Matrix (ι × Bool) (ι × Bool) ℂ)*xMat = 1 := by
  ext i j
  rw [x_left]
  simp [xMat,flip_inv,Matrix.one_apply]

omit [Fintype ι] in
theorem z_star : (zMat : Matrix (ι × Bool) (ι × Bool) ℂ)ᴴ = zMat := by
  ext ⟨i,b⟩ ⟨j,c⟩
  by_cases h : i=j
  · subst j
    cases b <;> cases c <;> simp [zMat,zSign,conjTranspose_apply]
  · have h' := Ne.symm h
    cases b <;> cases c <;> simp [zMat,conjTranspose_apply,h,h']

theorem z_square : (zMat : Matrix (ι × Bool) (ι × Bool) ℂ)*zMat = 1 := by
  rw [zMat,diagonal_mul_diagonal,← diagonal_one]
  congr 1
  funext i
  cases h : i.2 <;> simp [zSign,h]

def siteBlocks (A : Matrix (ι × Bool) (ι × Bool) ℂ) (b : Bool) : Matrix ι ι ℂ :=
  fun i j => A (i,b) (j,b)

omit [Fintype ι] [DecidableEq ι] in
theorem siteBlocks_hermitian {A : Matrix (ι × Bool) (ι × Bool) ℂ} (hA : A.IsHermitian)
    (b : Bool) : (siteBlocks A b).IsHermitian := by
  ext i j
  exact congrArg (fun M : Matrix (ι × Bool) (ι × Bool) ℂ => M (i,b) (j,b)) hA.eq

theorem zpinch_eq_blocks (A : Matrix (ι × Bool) (ι × Bool) ℂ) :
    midpoint A (zMat*A*zMatᴴ) = blockDiagonal (siteBlocks A) := by
  rw [z_star]
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;>
    simp [PlatypusFrenkelMidpoint.midpoint,zMat,diagonal_mul,mul_diagonal,blockDiagonal_apply,siteBlocks,zSign]
    <;> ring

theorem swap_blocks (A : Bool → Matrix ι ι ℂ) :
    xMat*blockDiagonal A*xMatᴴ = blockDiagonal (fun b => A (!b)) := by
  rw [x_star]
  ext ⟨i,b⟩ ⟨j,c⟩
  rw [x_right,x_left]
  cases b <;> cases c <;> simp [flip,blockDiagonal_apply]

omit [Fintype ι] [DecidableEq ι] in
theorem block_midpoint (A B : Bool → Matrix ι ι ℂ) :
    midpoint (blockDiagonal A) (blockDiagonal B) = blockDiagonal (fun b => midpoint (A b) (B b)) := by
  unfold PlatypusFrenkelMidpoint.midpoint
  rw [← blockDiagonal_add, ← blockDiagonal_smul]
  rfl

theorem block_twirl (A : Matrix (ι × Bool) (ι × Bool) ℂ) :
    let H := midpoint A (zMat*A*zMatᴴ)
    midpoint H (xMat*H*xMatᴴ) =
      blockDiagonal (fun _ : Bool => midpoint (siteBlocks A false) (siteBlocks A true)) := by
  dsimp only
  rw [zpinch_eq_blocks, swap_blocks,block_midpoint]
  congr 1
  funext b
  cases b <;> simp [PlatypusFrenkelMidpoint.midpoint,add_comm]

#print axioms zpinch_eq_blocks
#print axioms block_twirl
end PlatypusPauliBlocks
