module

public import Strichartz.CostPlan
import all Strichartz.CostPlan
public import Mathlib.Analysis.Real.Sqrt
import all Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
import all Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Cost
noncomputable section
open Real

theorem qpos : 0 < (Q:ℝ) := by norm_num [Q]

theorem Fee.pay {f : Fee} (hf : f.good = true) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*(f.w:ℝ)*√(x*y) ≤ Q*((f.u:ℝ)*x + f.v*y) := by
  have h : f.w^2 ≤ f.u*f.v*Q^2 := of_decide_eq_true hf
  have hr : (f.w:ℝ)^2 ≤ (f.u:ℝ)*f.v*(Q:ℝ)^2 := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hx hy)]
  have ha := mul_le_mul_of_nonneg_right hr (mul_nonneg hx hy)
  have hb := mul_nonneg (sq_nonneg (Q:ℝ)) (sq_nonneg ((f.u:ℝ)*x - f.v*y))
  linarith only [ha,hb]

theorem root {n d w : ℕ} (h : enough n d w = true) {x : ℝ} (hx : 0 ≤ x) :
    172/1000 * (Q:ℝ)^2 * √((n:ℝ)/d*x) ≤ 2*(w:ℝ)*√x := by
  have he : 0 < d ∧ 172^2*n*Q^4 ≤ 4*w^2*d*1000^2 := of_decide_eq_true h
  have hd : (0:ℝ) < d := by exact_mod_cast he.1
  have hr : (172:ℝ)^2*n*(Q:ℝ)^4 ≤ 4*(w:ℝ)^2*d*1000^2 := by exact_mod_cast he.2
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow (2*(w:ℝ)),Real.sq_sqrt hx]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hr hx]

variable (p : ℕ → ℝ)

theorem val_nn (hp : ∀ i, 0 ≤ p i) (s : Bag) : 0 ≤ val p s := by
  unfold val read
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (by positivity) (hp _)

theorem cost_nn (hp : ∀ i, 0 ≤ p i) (s : Grid) : 0 ≤ cost p s := by
  unfold cost
  apply List.sum_nonneg
  intro x hx
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (val_nn _ hp _) (val_nn _ hp _)

theorem val_scale (n : ℕ) (s : Bag) : val p (scale n s) = n*val p s := by
  simp only [val,scale,read,List.map_map,Function.comp_def,Nat.cast_mul,mul_assoc,
    List.sum_map_mul_left]

theorem cost_stretch (n : ℕ) (g : Grid) : cost p (stretch n g) = n*cost p g := by
  simp only [cost,stretch,List.map_map,Function.comp_def,val_scale,mul_assoc,List.sum_map_mul_left]

theorem cost_symm (g : Grid) : cost p (symm g) = 2*cost p g := by
  rw [symm,cost_append,two_mul]
  simp only [cost,List.map_map,Function.comp_def,Prod.swap,mul_comm]

theorem cost_squares (g : Grid) : cost p (cross g) ≤ cost p (diag g) := by
  induction g with
  | nil => exact le_rfl
  | cons a g ih =>
    change cost p ([(a.1,a.2),(a.2,a.1)] ++ cross g) ≤
      cost p ([(a.1,a.1),(a.2,a.2)] ++ diag g)
    rw [cost_append,cost_append]
    apply add_le_add _ ih
    simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith only [sq_nonneg (val p a.1 - val p a.2)]

end
end Strichartz.Cost
