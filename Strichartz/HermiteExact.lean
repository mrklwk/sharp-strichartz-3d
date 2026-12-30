module

public import Strichartz.HermiteFiniteInput
import all Strichartz.HermiteFiniteInput

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A rational implementation of the outer comparison, with an
exact conversion to the real inequality. -/
namespace Strichartz.Free.Stability.Hermite
open Finset Polynomial

def Kq (n i r : ℕ) : ℚ :=
  ∑ k ∈ range (r+1), (-1:ℚ)^k * i.choose k * (n-i).choose (r-k)

theorem Kq_cast (n i r : ℕ) : (Kq n i r:ℝ) = K n i r := by
  have h : gen n i = gen i i * gen (n-i) 0 := by simp [gen]
  rw [K,h,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Kq,Rat.cast_sum]
  apply sum_congr rfl
  intro k _
  change _ = K i i k * K (n-i) 0 (r-k)
  rw [K_last,K_first]
  push_cast
  rfl

def pq (n b : ℕ) := 2*(n.choose b:ℚ)/2^n

theorem pq_cast (n b : ℕ) : (pq n b:ℝ) = p n b := by
  unfold pq p
  push_cast
  rfl

namespace Row
variable (r : Row)

def xq (i : Index) : ℚ := ((r.read i).1:ℚ)/10^6
def hq (i : Index) : ℚ := ((r.read i).2:ℚ)/10^21
def zq (a b : ℕ) := (r.xq (a,b)+(r.l/2)^2*(1-pq (a+b) b))/(1+r.l/2)^2
def iq (i j : Index) :=
  min (line r.l r.lo (r.xq i+r.xq j)) (line r.l r.hi (r.xq i+r.xq j)) -
    r.hq i - r.hq j + (r.diag:ℚ)/10^21

theorem zq_cast (a b : ℕ) : (r.zq a b:ℝ) = r.z (a,b) := by
  simp only [zq,z,xq,x,pq_cast,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_one]

theorem iq_cast (i j : Index) : (r.iq i j:ℝ) = r.interior i j := by
  simp only [iq,interior,line,envelope,weight,intercept,xq,x,hq,h,Rat.cast_add,
    Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow,
    Rat.cast_one,Rat.cast_intCast,Rat.cast_min]

local instance (a b : ℕ) (i : Index) : Decidable (interiorRow a b i) := by
  unfold interiorRow endRow
  infer_instance

def rq (a b : ℕ) (i : Index) :=
  if interiorRow a b i then
    (4 * (a.choose i.1:ℚ) * b.choose i.2 * Kq (a+b) (i.1+i.2) b ^ 2 / 4^(a+b)) /
      r.iq i (other a b i) else 0

theorem rq_cast (a b : ℕ) (i : Index) : (r.rq a b i:ℝ) = r.reciprocal a b i := by
  unfold rq reciprocal entrySq
  split_ifs <;>
    simp only [iq_cast,Kq_cast,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
      Rat.cast_pow,Rat.cast_zero]

def outerCheck (a b : ℕ) : Bool := decide
  (r.zq a b * (1-pq (a+b) b + (∑ i ∈ box a b, r.rq a b i)/2) ≤ (1-pq (a+b) b)^2)

theorem checked_outer (ht : ∀ a b : ℕ, 2*r.cutoff ≤ a+b → a+b < 1944 →
    1/27 < pq (a+b) b → r.outerCheck a b = true) : r.Outer := by
  intro a b hl hu hp
  have hn : 1/27 < pq (a+b) b := by
    apply (Rat.cast_lt (K:=ℝ)).mp
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,pq_cast] using hp
  have h := ht a b hl hu hn
  rw [outerCheck,decide_eq_true_eq] at h
  simpa only [Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_pow,Rat.cast_sum,pq_cast,zq_cast,rq_cast] using
    (Rat.cast_le (K:=ℝ)).mpr h

/-- Skip blocks outside the outer region and the thin blocks. -/
def outerAt (a b : Fin 1944) : Bool :=
  if 2*r.cutoff ≤ a.val+b.val ∧ a.val+b.val < 1944 ∧ 1/27 < pq (a.val+b.val) b.val
  then r.outerCheck a.val b.val else true

theorem outer_of_at (ht : ∀ a b : Fin 1944, r.outerAt a b = true) : r.Outer := by
  apply checked_outer
  intro a b hl hu hp
  have h := ht ⟨a,by omega⟩ ⟨b,by omega⟩
  simpa only [outerAt,if_pos (And.intro hl (And.intro hu hp))] using h

end Row

def ExactInput := ∀ j : Fin 11, (row j.val).Tiny ∧ (row j.val).Matrices ∧
  ∀ a b : Fin 1944, (row j.val).outerAt a b = true

theorem ExactInput.finite (ht : ExactInput) : FiniteInput := by
  intro j hj
  obtain ⟨hq,hm,ho⟩ := ht ⟨j,hj⟩
  exact ⟨hq,hm,(row j).outer_of_at ho⟩

theorem table_of_exact_input (hf : Frames) (ht : ExactInput) : Table :=
  table_of_finite_input hf ht.finite

end Strichartz.Free.Stability.Hermite
