module

public import Strichartz.SignPlaneSmall
import all Strichartz.SignPlaneSmall
public import Mathlib.Data.Nat.Choose.Central
import all Mathlib.Data.Nat.Choose.Central

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Rational inequalities for the large blocks. In the high region it
suffices to know eleven upper bounds on binomial atoms for each scale. -/
noncomputable section
open Finset Real
namespace Strichartz.Projection.Schur

theorem b_step (k : ℕ) : b (k+1) = ((2*(k:ℝ)+1)/(2*(k:ℝ)+2))*b k := by
  have hc := Nat.succ_mul_centralBinom_succ k
  unfold Nat.centralBinom at hc
  have he := congrArg (Nat.cast (R := ℝ)) hc
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at he
  unfold b
  rw [pow_succ]
  field_simp
  linarith only [he]

theorem weight_eq (k : ℕ) : b k = Free.Gauss.Line.weight k := by
  induction k with
  | zero => norm_num [b,Free.Gauss.Line.weight]
  | succ k ih => rw [b_step,ih,Free.Gauss.Line.weight]

theorem b_anti : Antitone b := by
  apply antitone_nat_of_succ_le
  intro k
  rw [b_step]
  exact mul_le_of_le_one_left (b_pos k).le ((div_le_one (by positivity)).mpr (by linarith))

def maxQ (k : ℕ) := [1991,2016,2127,2177,2231,2370,2426,2531,2719,2783,2994].getD k 0
def maxY (k : ℕ) := [1902,1944,2017,2076,2154,2239,2323,2445,2537,2721,2823].getD k 0
def excess (k : ℕ) := [17229,6148,3405,2034,1190,606,170,0,0,0,0].getD k 0

def peak (p r n a : ℕ) :=
  every (fun t => decide (10000 * pick n t * p^(n-t) * r^t ≤ a * (p+r)^n)) n

private theorem all_peaks : every (fun k =>
    peak 107 200 (17-k) (maxQ k) && peak 93 100 (17-k) (maxY k)) 10 = true := by
  decide +kernel

theorem peak_bound {p r n a : ℕ} (h : peak p r n a = true) (hp : 0 < p+r) :
    ∀ t ≤ n, atom ((p:ℝ)/(p+r:ℝ)) n t ≤ (a:ℝ)/10000 := by
  intro t ht
  unfold peak at h
  have hi := of_decide_eq_true (every_true h t ht)
  rw [pick_eq ht] at hi
  have he := (Nat.cast_le (α := ℝ)).mpr hi
  push_cast at he
  have hr : 0 < (p+r:ℝ) := by exact_mod_cast hp
  apply le_of_mul_le_mul_right _ (pow_pos hr n)
  rw [atom_scale p r n t ht hp]
  linarith only [he]

theorem entry_peaks {k j l : ℕ} (hk : k ≤ 10) (he : 17-k ≤ j+l) (i : ℕ) :
    entry q l i j ≤ (maxQ k:ℝ)/10000 ∧
    entry y l j j ≤ (maxY k:ℝ)/10000 := by
  obtain ⟨hq,hy⟩ := Bool.and_eq_true _ _ |>.mp (every_true all_peaks k hk)
  have h₁ := peak_bound hq (by decide)
  have h₂ := peak_bound hy (by decide)
  norm_num only [Nat.cast_ofNat, show (107:ℝ)+200 = 307 by norm_num,
    show (93:ℝ)+100 = 193 by norm_num] at h₁ h₂
  exact ⟨entry_max (by norm_num : (0:ℝ) ≤ 107/307) (by norm_num) he h₁ i,
    entry_max (by norm_num : (0:ℝ) ≤ 93/193) (by norm_num) he h₂ j⟩

def over (k : ℕ) := (excess k:ℝ)/10000
def cost (k : ℕ) := (maxQ k : ℝ)/10000 * over k

private theorem excess_test : every (fun k => decide
    (pick (2*k) k * 100000 * 10000 * 10000 + 
     (5000+excess k) * 32138 * maxY k * 4^k ≤
      (5000+excess k) * 51100 * 10000 * 4^k)) 10 = true := by
  decide +kernel

theorem ratio_bound {k : ℕ} (hk : k ≤ 10) :
    b k ≤ (1/2 + over k) * (R - s*((maxY k:ℝ)/10000)) := by
  have hi := of_decide_eq_true (every_true excess_test k hk)
  rw [pick_eq (show k ≤ 2*k by omega)] at hi
  have he := (Nat.cast_le (α := ℝ)).mpr hi
  push_cast at he
  unfold b over R s
  rw [div_le_iff₀ (by positivity)]
  linarith only [he]

theorem excess_total : m * (1/2 * (1/(1-q)) + ∑ k ∈ range 11, cost k) ≤ 1 := by
  have he : subtotal (fun k => maxQ k * excess k) 10 = 62871290 := by decide +kernel
  rw [subtotal_eq] at he
  have hr := congrArg (Nat.cast (R := ℝ)) he
  push_cast at hr
  simp only [cost,over,div_mul_div_comm,← sum_div]
  rw [show 11 = 10+1 by rfl,hr]
  norm_num [m,q]

end Strichartz.Projection.Schur
