module

public import Strichartz.OuterExact
import all Strichartz.OuterExact

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Soundness of the finite recurrence. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Outer
open Finset

theorem excess_eq (n b B k : ℕ) (x y : ℤ) (l : List ℕ)
    (hk : k+l.length ≤ n) (hx : k*(x:ℝ) = k*K n (k-1) b) (hy : (y:ℝ) = K n k b) :
    (excess n b B k (n.choose k) x y l:ℝ) =
      ∑ i ∈ range l.length, mass n b (k+i) * (((l[i]?).getD B:ℝ) - B) := by
  induction l generalizing k x y with
  | nil => simp [excess]
  | cons a l ih =>
    simp only [List.length_cons] at hk
    have hn : k < n := by omega
    have hc : n.choose k*(n-k)/(k+1)=n.choose (k+1) :=
      Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_succ_right_eq n k).symm
    have hr : (↑(((n-2*(b:ℤ))*y-k*x)/(n-k:ℕ):ℤ):ℝ) = K n (k+1) b := by
      obtain ⟨z,hz⟩ := K_integer n (k+1) b
      have he : (n-2*(b:ℤ))*y-k*x=z*(n-k:ℕ) := by
        apply Int.cast_injective (α:=ℝ)
        simp only [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
        rw [hy,hx,hz,mul_comm (K _ _ _),K_rec n b k hn]
      rw [Int.ediv_eq_of_eq_mul_left (by omega : ((n-k:ℕ):ℤ) ≠ 0) he,hz]
    rw [excess,hc,Int.cast_add,ih (k+1) y _ (by omega)
      (by rw [Nat.add_sub_cancel,hy]) hr,List.length_cons,sum_range_succ',add_comm]
    congr 1
    · apply sum_congr rfl
      intro i _
      rw [List.getElem?_cons_succ,show k+(i+1)=k+1+i by omega]
    simp only [List.getElem?_cons_zero,Option.getD_some,Nat.add_zero,Int.cast_mul,
      Int.cast_sub,Int.cast_natCast,hy,mass]
    ring

def node (u : Plan) (n b : ℕ) :=
  (u.base:ℤ)*2^n*choose n b + 2*excess n b u.base 0 1 0 (choose n b) u.prices

theorem energy_node (u : Plan) (n b : ℕ) (hb : b ≤ n)
    (hm : 2*u.prices.length ≤ n) : energy u n b ≤ 2*(node u n b:ℝ)/4^n := by
  have h := cut_bound u n b u.prices.length u.base hm (fun k hk => by
    simp [Plan.price,List.getElem?_eq_none hk])
  refine h.trans_eq ?_
  have he := excess_eq n b u.base 0 0 (n.choose b) u.prices
    (by omega) (by simp) (by simp [K_first])
  simp only [Nat.choose_zero_right,Nat.zero_add] at he
  simp only [node,choose_eq _ _ hb,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,he,p,q,div_mul_eq_mul_div,← sum_div,mul_assoc,← mul_sum,Plan.price]
  rw [show (4:ℝ)^n=2^n*2^n by rw [← mul_pow];norm_num]
  field_simp
  ring

def Band.Z (w : Band) (x : ℝ) := (w.E+w.F*(1-x))/w.G

def Goal (u : Plan) (w : Band) (n b : ℕ) :=
  w.Z (p n b) * (1000*(1-p n b)+energy u n b) ≤ 1000*(1-p n b)^2

theorem inspect_sound {u : Plan} {w : Band} {n b : ℕ} (hb : b ≤ n)
    (hm : 2*u.prices.length ≤ n) (hn : 3 ≤ n) (hg : 0 < w.G)
    (hh : inspect u w n b = true) : Goal u w n b := by
  have hp := (p_lt hn b).le
  have hz : 0 ≤ w.Z (p n b) := div_nonneg
    (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp)))
      (Nat.cast_nonneg _)
  unfold Goal
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (energy_node u n b hb hm) _) hz).trans ?_
  simp only [inspect,decide_eq_true_eq] at hh
  change ((w.E:ℤ)*2^n+w.F*(2^n-2*(choose n b:ℤ)))*
      (1000*(2^n-2*(choose n b:ℤ))*2^n+2*node u n b) ≤
      1000*(w.G:ℤ)*2^n*(2^n-2*(choose n b:ℤ))*(2^n-2*(choose n b:ℤ)) at hh
  have h := (Int.cast_le (R:=ℝ)).mpr hh
  simp only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_ofNat,Int.cast_natCast,Int.cast_pow,
    choose_eq _ _ hb] at h
  rw [Band.Z,p,show (4:ℝ)^n=2^n*2^n by rw [← mul_pow];norm_num]
  field_simp
  linarith only [h]

end Strichartz.Free.Stability.Hermite.Outer
