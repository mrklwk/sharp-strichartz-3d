module

public import Strichartz.SignPlaneLaguerre
import all Strichartz.SignPlaneLaguerre

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational squares of the actual low-degree Laguerre tensor matrix. -/
noncomputable section
open Finset Real
namespace Strichartz.Projection.Schur.WeightedLow
set_option maxHeartbeats 1000000

def low (l : ℕ) := 2-l
def indices (H l : ℕ) : Finset ℕ := (range (H+1)).filter (fun i => low l ≤ i ∧ i + low l ≤ H)

def tensor (H l i j : ℕ) := V (2/5) l i j * V (2/5) l (H-i) (H-j)

def atomQ (n k : ℕ) : ℚ := (n.choose k:ℚ)*(2/5:ℚ)^(n-k)*(3/5:ℚ)^k
def entryQ (l i j : ℕ) : ℚ := ∑ k∈range (i+1),atomQ i k*atomQ (j+l) (k+l)
def squareQ (H l i j : ℕ) : ℚ :=
  ((i+l).choose l:ℚ)*((H-i+l).choose l:ℚ)*entryQ l i j^2*entryQ l (H-i) (H-j)^2 /
    (((j+l).choose l:ℚ)*((H-j+l).choose l:ℚ))

theorem atomQ_cast (n k : ℕ) : (atomQ n k:ℝ)=atom (2/5) n k := by
  unfold atomQ atom
  push_cast
  norm_num

theorem entryQ_cast (l i j : ℕ) : (entryQ l i j:ℝ)=entry (2/5) l i j := by
  unfold entryQ entry
  push_cast
  simp only [atomQ_cast]

theorem V_nonneg (l i j : ℕ) : 0≤V (2/5) l i j := by
  unfold V
  exact div_nonneg (mul_nonneg (C_pos _ _).le (entry_nn (by norm_num) (by norm_num) _ _ _))
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

theorem V_square (l i j : ℕ) : (V (2/5) l i j)^2=C l i*(entry (2/5) l i j)^2/C l j := by
  unfold V
  rw [div_pow,mul_pow,mul_pow,sq_sqrt (C_pos _ _).le,sq_sqrt (C_pos _ _).le]
  field_simp

theorem tensor_nonneg (H l i j : ℕ) : 0≤tensor H l i j :=
  mul_nonneg (V_nonneg _ _ _) (V_nonneg _ _ _)

theorem tensor_comm (H l i j : ℕ) : tensor H l i j=tensor H l j i := by
  unfold tensor
  rw [V_comm (2/5) l i j,V_comm (2/5) l (H-i) (H-j)]

theorem tensor_square (H l i j : ℕ) : (tensor H l i j)^2=(squareQ H l i j:ℝ) := by
  rw [tensor,mul_pow,V_square,V_square]
  unfold squareQ
  push_cast
  rw [entryQ_cast,entryQ_cast]
  unfold C
  ring

theorem tensor_le {H l i j r S : ℕ} (hS : 0<S)
    (h : squareQ H l i j≤(r:ℚ)^2/(S:ℚ)^2) : tensor H l i j≤(r:ℝ)/S := by
  apply (sq_le_sq₀ (tensor_nonneg _ _ _ _) (by positivity)).mp
  rw [tensor_square,div_pow]
  have hc := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at hc
  exact hc

end Strichartz.Projection.Schur.WeightedLow
