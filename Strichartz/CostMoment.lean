module

public import Strichartz.CostBound
import all Strichartz.CostBound
public import Strichartz.SharpXI
import all Strichartz.SharpXI

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! From block estimates to the joint inequality. The two normalized
majorants use the same probability vector. No combined estimate is
assumed in the definition of Blocks. -/
noncomputable section
open Real
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor PacketCancel

def Blocks (m A B P : ℝ) : Prop :=
  ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Cost.val p Cost.unit = 1 ∧
    m * (p 1 + 2*p 3) ≤ P ∧
    9/8*A ≤ m * Cost.Data.second p ∧
    |B| ≤ √m*m * Cost.Data.third p

theorem Blocks.valid {m A B P : ℝ} (h : Blocks m A B P) (hm : 0 ≤ m)
    (hp : P ≤ 3/5) : Valid m A B := by
  obtain ⟨p,hp₀,hu,hc,hq,hb⟩ := h
  have hs := mul_le_mul_of_nonneg_left (Cost.Data.bound p hp₀ hu) hm
  have ht : m*(172/1000*Cost.Data.third p) ≤ remainder m A := by
    unfold remainder
    linarith only [hs,hc,hp,hq]
  have hn : 0 ≤ Cost.Data.third p := by
    unfold Cost.Data.third Cost.Book.cubic
    apply add_nonneg <;> apply List.sum_nonneg <;> intro x hx <;>
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx <;> exact sqrt_nonneg _
  have hr := le_trans (show 0 ≤ m*(172/1000*Cost.Data.third p) by positivity) ht
  have hj := mul_le_mul_of_nonneg_left ht (sqrt_nonneg m)
  have hl : 172/1000*|B| ≤ √m*remainder m A := by linarith only [hb,hj]
  have he := pow_le_pow_left₀ (by positivity) hl 2
  rw [mul_pow,sq_abs,mul_pow,Real.sq_sqrt hm,← mul_pow] at he
  exact ⟨hr,he⟩

def BlockEstimates : Prop :=
  ∀ (S : Finset R3) (z : R3 → ℂ) (N : ℕ), 4 ≤ N →
    Cancel S (fun x => (z x).re) → Cancel S (fun x => (z x).im) →
    column S z ≤ 3/5 → 2 < mass S z N ∧ mass S z N < 809/191 →
      Blocks (mass S z N) (second S z N) (cubic S z N) (column S z)

theorem BlockEstimates.tests (h : BlockEstimates) : Tests := by
  intro S z N hn hx hy hc hm
  exact ((h S z N hn hx hy hc hm).valid ((by norm_num : (0:ℝ) ≤ 2).trans hm.1.le) hc).2

end Strichartz.Free.Gauss.PolynomialTest
