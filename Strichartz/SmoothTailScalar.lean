module

public import Strichartz.SmoothGap
import all Strichartz.SmoothGap
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import all Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import all Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.FieldSimp
import all Mathlib.Tactic.FieldSimp

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # From two-index estimates to the squared tail ratio

A tail of positive squared mass contains at least one index whose ratio is
no larger than its weighted mean. For that index the two-variable
Cauchy–Schwarz inequality gives the required mixed estimate.
-/
namespace Strichartz.Free.Smooth

private theorem pick_tail {ι : Type} {w b : ι → ℝ} {Q M : ℝ}
    (hw : ∀ i, 0 < w i) (hs : HasSum (fun i => w i^2) (Q^2))
    (hm : HasSum (fun i => w i*b i) M) (hQ : 0 < Q) :
    ∃ i, Q^2 * (b i / w i) ≤ M := by
  rcases isEmpty_or_nonempty ι with he|hn
  · have h : (0:ℝ) = Q^2 := by simpa using hs.tsum_eq
    exact ((pow_pos hQ 2).ne h).elim
  obtain ⟨i⟩ := hn
  by_contra! h
  have hi (j : ι) : M*w j^2 < Q^2*(w j*b j) := by
    have hj := h j
    rw [← mul_div_assoc,lt_div_iff₀ (hw j)] at hj
    linarith only [mul_lt_mul_of_pos_right hj (hw j)]
  have hh := hasSum_lt (i := i) (fun j => (hi j).le) (hi i)
    (hs.mul_left M) (hm.mul_left (Q^2))
  exact (ne_of_lt hh) (mul_comm M (Q^2))

private theorem mix_cs {L B Q w b : ℝ} (hw : 0 < w) (hb : 0 < b)
    (hL : 0 < L) (hB : 0 < B) :
    (L+Q)^2 ≤ (L/B+w/b)*(L*B+Q^2*(b/w)) := by
  have h : (L/B+w/b)*(L*B+Q^2*(b/w)) - (L+Q)^2 =
      L/(B*w*b)*(B*w-Q*b)^2 := by
    field_simp
    ring
  rw [← sub_nonneg, h]
  positivity

theorem mix_bound {ι : Type} {w b : ι → ℝ} {L B Q M c : ℝ}
    (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 < b i) (hL : 0 < L)
    (hB : 0 < B) (hc : 0 ≤ c) (hs : HasSum (fun i => w i^2) (Q^2))
    (hm : HasSum (fun i => w i*b i) M) (hP : L*B+M ≤ L^2+Q^2)
    (hp : ∀ i, c*(L/B+w i/b i)^2 ≤ 2) (hQ : 0 < Q) :
    c*(1+Q/L)^4 ≤ 2*(1+(Q/L)^2)^2 := by
  obtain ⟨i,hi⟩ := pick_tail hw hs hm hQ
  have hi' : L*B+Q^2*(b i/w i) ≤ L^2+Q^2 := (add_le_add le_rfl hi).trans hP
  have h₁ := hw i
  have h₂ := hb i
  have h := (mix_cs h₁ h₂ hL hB).trans (mul_le_mul_of_nonneg_left hi' (by positivity))
  have hnorm : (1+Q/L)^2 ≤ (L/B+w i/b i)*(1+(Q/L)^2) := by
    rw [show (1+Q/L)^2 = (L+Q)^2/L^2 by field_simp,
      show 1+(Q/L)^2 = (L^2+Q^2)/L^2 by field_simp,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hnorm 2) hc
  rw [← pow_mul, mul_pow, ← mul_assoc] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hp i) (sq_nonneg _))

end Strichartz.Free.Smooth
