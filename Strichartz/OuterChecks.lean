module

public import Strichartz.OuterBalance
import all Strichartz.OuterBalance

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Arithmetic certificates for the angular majorants. The reciprocal
weights are rounded up in thousandths and packed by degree. -/
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

structure Affine where
  slope : ℕ
  fine : ℕ

def Affine.good (f : Affine) (r : Row) (w : ℚ) :=
  decide (f.slope ≤ w*10^9 ∧
    -(f.fine:ℚ) ≤ 10^15*(line r.l w (r.c/10^6) - (r.diag:ℚ)/10^21))

def Affine.test (f : Affine) (x v : ℕ) :=
  decide (10^18 + f.fine*v ≤ x*f.slope*v)

theorem Affine.sound {f : Affine} {r : Row} {w : ℚ} {x v : ℕ}
    (hg : f.good r w = true) (ht : f.test x v = true) :
    1000 ≤ v * (line r.l w (x/10^6 + r.c/10^6) - (r.diag:ℚ)/10^21) := by
  simp only [good,test,decide_eq_true_eq] at hg ht
  have h : (10:ℚ)^18 + f.fine*v ≤ x*f.slope*v := by exact_mod_cast ht
  unfold line at *
  linarith only [h,mul_le_mul_of_nonneg_left hg.1
    (show (0:ℚ) ≤ x*v by positivity),mul_le_mul_of_nonneg_left hg.2 (Nat.cast_nonneg (α:=ℚ) v)]

structure Plan where
  low : Affine
  high : Affine
  base : ℕ
  prices : List ℕ
  majorants : List ℕ

def Plan.price (u : Plan) (k : ℕ) : ℕ := (u.prices[k]?).getD u.base

def Plan.v (u : Plan) (k i : ℕ) : ℕ :=
  ((u.majorants[k]?).getD 0 / 65536^i) % 65536

def checkCell (r : Row) (u : Plan) (k i : ℕ) : Bool :=
  decide ((i < k/2 → u.v k i ≤ u.v k (i+1)) ∧
    (2 ≤ k-i →
      if k < 8 then 1000 ≤ u.v k i * r.iq (i,k-i) (208,0)
      else u.low.test (r.read (i,k-i)).1 (u.v k i) = true ∧
        u.high.test (r.read (i,k-i)).1 (u.v k i) = true))

def choose (n k : ℕ) := n.factorial / (k.factorial * (n-k).factorial)

theorem choose_eq (n k : ℕ) (h : k ≤ n) : choose n k = n.choose k := by
  have hh := Nat.choose_mul_factorial_mul_factorial h
  rw [mul_assoc] at hh
  exact Nat.div_eq_of_eq_mul_left (by positivity) hh.symm

def checkMean (r : Row) (u : Plan) (k : ℕ) : Bool :=
  decide (((List.range (k+1)).map fun i =>
    choose r.cutoff i * choose r.cutoff (k-i) * u.v k (min i (k-i))).sum ≤
    choose (2*r.cutoff) k * u.price k)

def verify (r : Row) (u : Plan) : Bool :=
  decide (0 < u.base ∧ u.prices.length ≤ r.cutoff ∧
    1000 ≤ u.base*r.iq (208,0) (208,0) ∧ u.low.good r r.lo = true ∧ u.high.good r r.hi = true) &&
  (List.range r.cutoff).all (fun k => checkMean r u k &&
    (List.range (k/2+1)).all (checkCell r u k))

variable {r : Row} {u : Plan}

theorem cells (hh : verify r u = true) (k : ℕ) (hk : k < r.cutoff) :
    checkMean r u k = true ∧ ∀ i : ℕ, i ≤ k/2 → checkCell r u k i = true := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.lt_succ_iff] at hh
  exact hh.2 k hk

theorem coefficients (hh : verify r u = true) (k : ℕ) (hk : k < r.cutoff)
    (a b : ℕ) (hn : 2*r.cutoff ≤ a+b) :
    mix a b k (u.v k) ≤ (a+b).choose k * u.price k := by
  obtain ⟨hm,hc⟩ := cells hh k hk
  apply balanced r.cutoff k (by omega) _ _ _ _ _ _ hn
  · intro i hi
    have h := hc i hi.le
    simp only [checkCell,decide_eq_true_eq] at h
    exact h.1 hi
  rw [checkMean,decide_eq_true_eq,choose_eq _ k (by omega)] at hm
  refine le_trans (le_of_eq ?_) hm
  rw [mix,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range_succ_iff.mp hi
  rw [choose_eq _ i (by omega),choose_eq _ (k-i) (by omega)]

theorem local_cost (hh : verify r u = true) (hr : r.check = true)
    (i j : Index) (hi : 2 ≤ max i.1 i.2) (hk : i.1+i.2 < r.cutoff)
    (hj : r.cutoff ≤ j.1+j.2) :
    1000 ≤ u.v (i.1+i.2) (min i.1 i.2) * r.interior i j := by
  have e : r.read (min i.1 i.2,i.1+i.2-min i.1 i.2) = r.read i := by
    have he : i.1+i.2-min i.1 i.2=max i.1 i.2 := by omega
    simp only [Row.read,he,min_add_max,min_eq_left (show min i.1 i.2 ≤ max i.1 i.2 by omega)]
  have f : r.read (208,0) = r.read j :=
    (r.tail_read hr (by decide)).trans (r.constant_from hr hj).symm
  have hc := (cells hh _ hk).2 (min i.1 i.2) (by omega)
  simp only [checkCell,decide_eq_true_eq] at hc
  have cost := hc.2 (by omega)
  have hu : 1000 ≤ (u.v (i.1+i.2) (min i.1 i.2):ℚ) *
      r.iq (min i.1 i.2,i.1+i.2-min i.1 i.2) (208,0) := by
    split at cost
    · exact cost
    rename_i hk'
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
    rw [e] at cost
    have h₁ := Affine.sound hh.1.2.2.2.1 cost.1
    have h₂ := Affine.sound hh.1.2.2.2.2 cost.2
    have es : (r.read i).2 = r.diag := by
      simp only [Row.read,if_neg hk',if_pos hk]
    rw [Row.iq]
    simp only [Row.xq,Row.hq,e,r.tail_read hr (i:=(208,0)) (by decide),es]
    rcases le_total (line r.l r.lo ((r.read i).1/10^6 + r.c/10^6))
        (line r.l r.hi ((r.read i).1/10^6 + r.c/10^6)) with h|h
    · rw [min_eq_left h]
      linarith only [h₁]
    · rw [min_eq_right h]
      linarith only [h₂]
  have h := (Rat.cast_le (K:=ℝ)).mpr hu
  rw [Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast,Row.iq_cast] at h
  simpa only [Row.interior,Row.x,Row.h,e,f] using h

theorem global_cost (hh : verify r u = true) (hr : r.check = true)
    (i j : Index) (hi : r.cutoff ≤ i.1+i.2) (hj : r.cutoff ≤ j.1+j.2) :
    1000 ≤ u.base * r.interior i j := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hh
  have h := (Rat.cast_le (K:=ℝ)).mpr hh.1.2.2.1
  rw [Rat.cast_ofNat,Rat.cast_mul,Rat.cast_natCast,Row.iq_cast] at h
  simpa only [Row.interior,Row.x,Row.h,r.constant_from hr hi,r.constant_from hr hj,
    r.tail_read hr (i:=(208,0)) (by decide)] using h

end Strichartz.Free.Stability.Hermite.Outer
