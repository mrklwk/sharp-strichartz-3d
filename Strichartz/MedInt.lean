module

public import Strichartz.MedGram
import all Strichartz.MedGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer dual matrices for the planar blocks. Neither eigenvalue
approximations nor the rounding of rotation matrices is required. -/
namespace Strichartz.Free.Stability.Hermite.Medium
open Finset Gauss

def total (n : ℕ) (f : ℕ → ℤ) : ℤ := Nat.rec 0 (fun i acc => acc + f i) n

theorem total_eq (n : ℕ) (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ,← ih]; rfl

def kZ (n i r : ℕ) : ℤ :=
  total (r+1) fun k => (-1:ℤ)^k * nchoose i k * nchoose (n-i) (r-k)
where
  nchoose (a b : ℕ) := Nat.fast_choose a b

theorem kZ_cast (n i r : ℕ) : (kZ n i r:ℝ) = K n i r := by
  rw [← Kq_cast,kZ,total_eq,Kq]
  simp only [kZ.nchoose,Nat.choose_eq_fast_choose]
  push_cast
  rfl

variable (a b : ℕ)

def M (s : ℕ) (c : Index → ℕ) (r t : Col a b) : ℤ :=
  (if r=t then (↑(s * 2^(a+b) * Nat.fast_choose a r * Nat.fast_choose b r):ℤ) else 0) -
    total (a+1) fun i => total (b+1) fun j =>
      (↑(c (i,j) * Nat.fast_choose a i * Nat.fast_choose b j):ℤ) *
        (kZ a i r * kZ b j r) * (kZ a i t * kZ b j t)

theorem M_cast (s : ℕ) (c : Index → ℕ) (r t : Col a b) :
    (M a b s c r t:ℝ) = kernel a b s (fun i => c i) r t := by
  simp only [M,kernel,total_eq,box,sum_product,D_sq,B_sq,P,Nat.choose_eq_fast_choose]
  simp only [Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,Nat.cast_mul,
    Int.cast_pow,Int.cast_ofNat,Nat.cast_pow,Nat.cast_ofNat,Int.cast_sum,Int.cast_mul,kZ_cast,mul_assoc]

def check (s : ℕ) (c : Index → ℕ) : Bool :=
  Bareiss.run (M a b s c) 1 (List.finRange (min a b+1))

theorem contra_int {s : ℕ} {c : Index → ℕ} (h : check a b s c = true) :
    Contra a b s (fun i => c i) := by
  apply contra_gram
  have he := Bareiss.sound (M:=M a b s c) (d:=1) (c:=1)
    (ps:=List.finRange (min a b+1)) h (by decide) (by decide)
  unfold RatTest.Positive at he
  simpa only [Bareiss.lift,Int.cast_one,mul_one,div_one,Rat.cast_intCast,M_cast]
    using he

end Strichartz.Free.Stability.Hermite.Medium
