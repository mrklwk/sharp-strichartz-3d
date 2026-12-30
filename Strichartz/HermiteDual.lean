module

public import Strichartz.HermiteMatrix
import all Strichartz.HermiteMatrix

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A weighted contraction estimate using the two endpoint rows only.
The test applies to nonsymmetric complex vectors as well. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset

def cost (a b : ℕ) (c : ℝ) (i : Index) :=
  1 + (if i=(0,0) then c else 0) + (if i=(a,b) then c else 0)

def endRow (a b : ℕ) (i : Index) := i=(0,0) ∨ i=(a,b)

theorem cost_pos (a b : ℕ) {c : ℝ} (hc : 0 ≤ c) (i : Index) :
    1 ≤ cost a b c i := by
  unfold cost
  split_ifs <;> linarith

theorem cost_edge (a b : ℕ) {c : ℝ} (hc : 0 ≤ c) {i : Index} (hi : endRow a b i) :
    1+c ≤ cost a b c i := by
  unfold cost
  rcases hi with rfl|rfl <;> split_ifs <;> first | contradiction | linarith

variable (a b : ℕ)

theorem synthesis {c q : ℝ} (hc : 0 ≤ c) (hp : c * p (a+b) b ≤ q) (u : ℕ → ℝ) :
    ∑ i ∈ box a b, cost a b c i * applyZ a b u i ^ 2 ≤
      (1+q) * ∑ r ∈ cols a b, u r ^ 2 := by
  have he := mul_le_mul_of_nonneg_left (edge_bound a b u (0,0) (.inl rfl)) hc
  have hf := mul_le_mul_of_nonneg_left (edge_bound a b u (a,b) (.inr rfl)) hc
  have hh := mul_le_mul_of_nonneg_right hp (sum_nonneg (s:=cols a b) (fun i _ => sq_nonneg (u i)))
  have h0 : (0,0) ∈ box a b := by simp [box]
  have h1 : (a,b) ∈ box a b := by simp [box]
  simp only [cost,add_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    if_pos h0,if_pos h1,isometry]
  linarith only [he,hf,hh]

private theorem square (u v w s t : ℝ) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hw : v = 0 ∨ t ≤ s*w) :
    2*t*(v*u) ≤ s*u^2 + t*(w*v^2) := by
  rcases hw with rfl|hw
  · simp only [zero_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
  linarith only [sq_nonneg (s*u-t*v),
    mul_le_mul_of_nonneg_right hw (mul_nonneg ht (sq_nonneg v))]

theorem weighted {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hp : c*p (a+b) b ≤ q)
    (w v : Index → ℝ) (hw : ∀ i ∈ box a b, v i = 0 ∨ 1+q ≤ cost a b c i*w i) :
    ∑ r ∈ cols a b, adj a b v r ^ 2 ≤ ∑ i ∈ box a b, w i * v i ^ 2 := by
  let u := adj a b v
  have h := sum_le_sum (s:=box a b) fun i hi =>
    square (applyZ a b u i) (v i) (w i) _ _ (cost_pos a b hc i)
      (show 0 ≤ 1+q by linarith) (hw i hi)
  have h' : ∑ i ∈ box a b, v i * applyZ a b u i = ∑ r ∈ cols a b, u r ^ 2 := by
    rw [pairing]
    simp only [u,sq]
  rw [← mul_sum,h',sum_add_distrib,← mul_sum] at h
  change (∑ r ∈ cols a b, u r ^ 2) ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < 1+q by linarith)
  linarith only [h,synthesis a b hc hp u]

def projected (v : Index → ℂ) :=
  ∑ r ∈ cols a b, ‖∑ i ∈ box a b, (Z a b i r:ℂ)*v i‖^2

theorem weighted_complex {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hp : c*p (a+b) b ≤ q)
    (w : Index → ℝ) (v : Index → ℂ)
    (hw : ∀ i ∈ box a b, v i = 0 ∨ 1+q ≤ cost a b c i*w i) :
    projected a b v ≤ ∑ i ∈ box a b, w i * ‖v i‖ ^ 2 := by
  have hr := weighted a b hc hq hp w (fun i => (v i).re)
    (fun i hi => (hw i hi).imp_left (fun h => by simp [h]))
  have hs := weighted a b hc hq hp w (fun i => (v i).im)
    (fun i hi => (hw i hi).imp_left (fun h => by simp [h]))
  simp only [projected,Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_add,sum_add_distrib]
  simpa only [adj,sq] using add_le_add hr hs

end Strichartz.Free.Stability.Hermite
