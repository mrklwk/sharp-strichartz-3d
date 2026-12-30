module

public import Strichartz.TripleBlockTransfer
import all Strichartz.TripleBlockTransfer

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Completing a pointwise square transfers the invariant polynomial
estimate to a distance bound for every vector supported on allowed
indices. In particular it applies to the orthogonal projection. -/
open Finset
namespace Strichartz.TripleBlock

private theorem smallQ (a b c : ℕ) (hs : a+b+c < 3) : 0 ≤ (q a b c : ℝ) := by
  have hh : ∀ i j k : Fin 3, (i.val+j.val+k.val < 3) → 0 ≤ q i j k := by
    decide +kernel
  exact_mod_cast hh ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ hs

theorem low_all (n : ℕ) (hn : n < 19) (z : Col n → ℂ) :
    0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) *
        ‖entry (poly n z) a b c‖^2 := by
  by_cases h : 3 ≤ n
  · exact low n h hn z
  refine sum_nonneg fun a ha => sum_nonneg fun b hb => ?_
  simp at ha hb
  exact mul_nonneg (mul_nonneg (smallQ a b (n-a-b) (by omega)) (by positivity)) (sq_nonneg _)

theorem pointwise (a b c : ℕ) (hd : d a b c < 1) (u v : ℂ)
    (hu : forbidden a b c → u = 0) :
    (d a b c : ℝ) * ‖u‖^2 + (q a b c : ℝ) * ‖v‖^2 ≤ ‖u-v‖^2 := by
  unfold q
  split
  · next hf => simp [hu hf]
  · have hp : 0 < 1 - (d a b c : ℝ) := sub_pos.mpr (by exact_mod_cast hd)
    push_cast
    field_simp
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    linarith only [sq_nonneg ((1-(d a b c : ℝ))*u.re-v.re),
                   sq_nonneg ((1-(d a b c : ℝ))*u.im-v.im)]

private theorem x_trim (i : ℕ) : x (min i 18) = x i := by
  by_cases hi : i ≤ 18
  · rw [min_eq_left hi]
  rw [min_eq_right (by omega : 18 ≤ i)]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 10 ≤ i)
  rw [hk,add_comm]
  rfl

theorem d_bounds (a b c : ℕ) : 0 ≤ d a b c ∧ d a b c < 1 := by
  have h0 (i : ℕ) : min i 18 = 0 ↔ i = 0 := by omega
  have he := (validD (a:=min a 18) (b:=min b 18) (c:=min c 18)
    (by omega) (by omega) (by omega)).2
  simpa only [d,pair,h0,x_trim] using he

theorem gap (n : ℕ) (v : ℕ → ℕ → ℕ → ℂ)
    (hv : 0 ≤ ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (q a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) * ‖v a b c‖^2)
    (h : ℕ → ℕ → ℕ → ℂ)
    (hh : ∀ a b c, a+b+c = n → forbidden a b c → h a b c = 0) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (d a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c‖^2) ≤
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c - v a b c‖^2 := by
  refine (le_add_of_nonneg_right hv).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun b hb => ?_
  simp at ha hb
  have hd := (d_bounds a b (n-a-b)).2
  have he := pointwise a b (n-a-b) hd _ (v a b (n-a-b)) (hh a b _ (by omega))
  dsimp only
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity))
  ring

theorem low_gap (n : ℕ) (hn : n < 19) (z : Col n → ℂ)
    (h : ℕ → ℕ → ℕ → ℂ)
    (hh : ∀ a b c, a+b+c = n → forbidden a b c → h a b c = 0) :
    (∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      (d a b c : ℝ) * ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c‖^2) ≤
    ∑ a ∈ range (n+1), ∑ b ∈ range (n-a+1),
      let c := n-a-b
      ↑(a.factorial * b.factorial * c.factorial) * ‖h a b c - entry (poly n z) a b c‖^2 := by
  exact gap n (entry (poly n z)) (low_all n hn z) h hh

end Strichartz.TripleBlock
