module

public import Strichartz.HermiteExact
import all Strichartz.HermiteExact
public import Strichartz.MedBareiss
import all Strichartz.MedBareiss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Weighted duality for the rectangular Hermite matrices
The multiplier assigned to an omitted row can be zero. This avoids
any lower-bound condition on the weight at a forbidden mode. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Medium
open Finset Real

private theorem young {u v w s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c)
    (hw : v = 0 ∨ s ≤ c*w) :
    2*s*(v*u) ≤ c*u^2+s*(w*v^2) := by
  rcases hw with rfl|hw
  · simpa using mul_nonneg hc (sq_nonneg u)
  have hc' : 0 < c := hc.lt_of_ne (by
    intro h
    rw [← h,zero_mul] at hw
    exact hs.not_ge hw)
  apply le_of_mul_le_mul_left _ hc'
  linarith only [sq_nonneg (c*u-s*v),
    mul_le_mul_of_nonneg_right hw (mul_nonneg hs.le (sq_nonneg v))]

variable (a b : ℕ) {s : ℝ} {c : Index → ℝ}

def Contra (s : ℝ) (c : Index → ℝ) : Prop :=
  ∀ u : ℕ → ℝ, ∑ i ∈ box a b, c i * applyZ a b u i ^ 2 ≤
    s * ∑ r ∈ cols a b, u r ^ 2

theorem real_bound (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (ht : Contra a b s c)
    (w v : Index → ℝ) (hw : ∀ i ∈ box a b, v i = 0 ∨ s ≤ c i*w i) :
    ∑ r ∈ cols a b, adj a b v r ^ 2 ≤ ∑ i ∈ box a b, w i * v i ^ 2 := by
  let u := adj a b v
  have h := sum_le_sum (s:=box a b) fun i hi =>
    young (u:=applyZ a b u i) hs (hc i) (hw i hi)
  have h' : ∑ i ∈ box a b, v i * applyZ a b u i = ∑ r ∈ cols a b, u r ^ 2 := by
    rw [pairing]
    simp only [u,sq]
  rw [← mul_sum,h',sum_add_distrib,← mul_sum] at h
  change (∑ r ∈ cols a b, u r ^ 2) ≤ _
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,ht u]

theorem complex_bound (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (ht : Contra a b s c)
    (w : Index → ℝ) (v : Index → ℂ)
    (hw : ∀ i ∈ box a b, v i = 0 ∨ s ≤ c i*w i) :
    projected a b v ≤ ∑ i ∈ box a b, w i * ‖v i‖ ^ 2 := by
  have hr := real_bound a b hs hc ht w (fun i => (v i).re)
    (fun i hi => (hw i hi).imp_left (fun h => by simp [h]))
  have hi := real_bound a b hs hc ht w (fun i => (v i).im)
    (fun i hi => (hw i hi).imp_left (fun h => by simp [h]))
  simp only [projected,Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.re_ofReal_mul,Complex.im_ofReal_mul,mul_add,sum_add_distrib]
  simpa only [adj,sq] using add_le_add hr hi

def D (r : ℕ) := √((2:ℝ)^a * a.choose r) * √((2:ℝ)^b * b.choose r)
def B (i : Index) := √(a.choose i.1:ℝ) * √(b.choose i.2:ℝ)
def P (i : Index) (r : ℕ) := K a i.1 r * K b i.2 r

theorem D_pos (r : ℕ) (hr : r ∈ cols a b) : 0 < D a b r := by
  have hm := le_min_iff.mp (mem_range_succ_iff.mp hr)
  have h₁ := Nat.choose_pos hm.1
  have h₂ := Nat.choose_pos hm.2
  unfold D
  positivity

theorem D_sq (r : ℕ) : D a b r ^ 2 =
    2^(a+b)*(a.choose r:ℝ)*b.choose r := by
  simp only [D,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 2^a * a.choose r),
    sq_sqrt (by positivity : (0:ℝ) ≤ 2^b * b.choose r),pow_add]
  ring

theorem B_sq (i : Index) : B a b i ^ 2 = (a.choose i.1:ℝ)*b.choose i.2 := by
  simp only [B,mul_pow,sq_sqrt (Nat.cast_nonneg _)]

theorem formulas (u : ℕ → ℝ) :
    (∀ i, applyZ a b u i = B a b i *
      ∑ r ∈ cols a b, P a b i r * (u r / D a b r)) ∧
    ∑ r ∈ cols a b, u r^2 =
      ∑ r ∈ cols a b, D a b r ^ 2 * (u r / D a b r)^2 := by
  constructor
  · intro i
    rw [applyZ,mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [Z,R,R,D,P,B,div_mul_div_comm]
    ring
  · refine sum_congr rfl fun r hr => ?_
    rw [← mul_pow,mul_div_cancel₀ _ (D_pos a b r hr).ne']

end Strichartz.Free.Stability.Hermite.Medium
