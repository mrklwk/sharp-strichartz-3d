module

public import Strichartz.CostTail
import all Strichartz.CostTail
public import Strichartz.CostPartition
import all Strichartz.CostPartition

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Summation over output degrees in the normalized cubic form.
A low or intermediate block has a single squared estimate. In a
tail block we use one fourth-power estimate per output degree, with
two separate sums of squared masses. -/
noncomputable section
open Finset Real
namespace Strichartz.Cost

def Bid.estimate (p : ℕ → ℝ) (b : Bid) (c : ℝ) :=
  c^2 ≤ (b.n:ℝ)/b.d * (val p (ids b.a) * val p (ids b.b) * val p (ids b.c))

theorem Bid.estimate.le {p : ℕ → ℝ} {b : Bid} {c : ℝ} (h : b.estimate p c) :
    |c| ≤ Bid.term p b := (Real.sqrt_sq_eq_abs c).symm.trans_le (Real.sqrt_le_sqrt h)

def Tail.estimate (p : ℕ → ℝ) (t : Tail) (c : ℝ) :=
  ∃ (D : Finset ℕ) (u v r : ℕ → ℝ), (∀ d, 0 ≤ u d) ∧ (∀ d, 0 ≤ v d) ∧
    (∑ d ∈ D, u d) ≤ cost p t.g ∧ (∑ d ∈ D, v d) ≤ val p (ids t.c) ∧
    c = ∑ d ∈ D, r d ∧
    ∀ d ∈ D, 28 ≤ d ∧ (r d)^4 ≤ Radial.square (d/2)*(u d*v d)^2

theorem Tail.estimate.le {p : ℕ → ℝ} {t : Tail} {c : ℝ} (h : t.estimate p c) :
    |c| ≤ Tail.term p t := by
  obtain ⟨D,u,v,r,hu,hv,hU,hV,rfl,h⟩ := h
  have hat (d : ℕ) (hd : d ∈ D) : |r d| ≤ √(47/50)*(√(u d)*√(v d)) := by
    rw [← sqrt_mul (hu _),← sqrt_mul (by norm_num : (0:ℝ) ≤ 47/50),← sqrt_sq_eq_abs]
    apply sqrt_le_sqrt
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (hu _) (hv _)))).mp
    rw [← pow_mul,mul_pow (47/50:ℝ)]
    exact (h d hd).2.trans (mul_le_mul_of_nonneg_right
      (Radial.tail (h d hd).1).le (sq_nonneg _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hat).trans ?_)
  rw [← mul_sum,term,sqrt_mul (by norm_num : (0:ℝ) ≤ 47/50)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (Real.sum_sqrt_mul_sqrt_le D hu hv).trans
  rw [← sqrt_mul (sum_nonneg fun i _ => hu i)]
  exact sqrt_le_sqrt (mul_le_mul hU hV (sum_nonneg fun i _ => hv i)
    ((sum_nonneg fun i _ => hu i).trans hU))

theorem collect {α : Type} (s : List α) (f g : α → ℝ)
    (h : ∀ a ∈ s, |f a| ≤ g a) : |(s.map f).sum| ≤ (s.map g).sum := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))

namespace Data
def Contributions (p : ℕ → ℝ) (m B : ℝ) :=
  ∃ (b : Bid → ℝ) (t : Tail → ℝ),
    B = √m*m*((bids.map b).sum + (tails.map t).sum) ∧
    (∀ i ∈ bids, i.estimate p (b i)) ∧ (∀ j ∈ tails, j.estimate p (t j))

theorem Contributions.le {p : ℕ → ℝ} {m B : ℝ} (h : Contributions p m B)
    (hm : 0 ≤ m) : |B| ≤ √m*m*third p := by
  obtain ⟨b,t,rfl,hb,ht⟩ := h
  rw [abs_mul,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) hm)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (abs_add_le _ _).trans (add_le_add
    (collect bids b (Bid.term p) fun i hi => (hb i hi).le)
    (collect tails t (Tail.term p) fun i hi => (ht i hi).le))

end Data
end Strichartz.Cost
