module

public import Strichartz.SphProductTrace
import all Strichartz.SphProductTrace

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Multiplication of two zonal harmonics. Remove the traces of each
factor independently, multiply the remaining powers, then restore the
harmonic decomposition of that single power. The target degree fixes
the number of traces in the last step, so only two sums are needed. -/
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Tensor

private def component (d c : ℕ) : ℚ :=
  if c ≤ d ∧ c%2 = d%2 then sphBeta ((d-c)/2) c else 0

def tracePair (a b c i j : ℕ) : ℚ :=
  let m := a-2*i
  let n := b-2*j
  if c ≤ m+n ∧ c%2 = (m+n)%2 then
    sphTrace a i * sphTrace b j * (Nat.fast_choose (m+n) m : ℚ) * sphBeta ((m+n-c)/2) c
  else 0

/-- The coefficient of degree c in the product of degrees a and b.
All numbers are rational. The trace denominators are finite integer
products, and the binomial coefficient uses descending factorials. -/
def sphMul (a b c : ℕ) : ℚ :=
  if c ≤ a+b ∧ c%2 = (a+b)%2 then
    ∑ i ∈ range (a/2+1), ∑ j ∈ range (b/2+1), tracePair a b c i j
  else 0

theorem sphMul_zero (a b c : ℕ) (h : a+b < c) : sphMul a b c = 0 := by
  rw [sphMul,if_neg (by omega)]

theorem sphMul_parity (a b c : ℕ) (h : c%2 ≠ (a+b)%2) : sphMul a b c = 0 := by
  rw [sphMul,if_neg (by omega)]

private theorem sphMul_sum (a b c : ℕ) :
    sphMul a b c = ∑ i ∈ range (a/2+1), ∑ j ∈ range (b/2+1), tracePair a b c i j := by
  rw [sphMul]
  split
  · rfl
  · symm
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    rw [mem_range] at hi hj
    unfold tracePair
    dsimp only
    rw [if_neg (by omega)]

private theorem power_mul (m n : ℕ) (x y : R3) :
    P m x y * P n x y = ((Nat.fast_choose (m+n) m : ℚ):ℝ) * P (m+n) x y := by
  have hf : ((m+n).factorial:ℝ) = ((m+n).choose m:ℝ) * m.factorial * n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+n by omega)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hc : ((m+n).choose m:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show m ≤ m+n by omega)).ne'
  simp only [P,Pi.smul_apply,smul_eq_mul,g,← Nat.choose_eq_fast_choose,Rat.cast_natCast,pow_add,hf]
  field_simp

/-- Reindex the radial expansion by the surviving angular degree, padding
with zeros up to any larger degree N. -/
private theorem expanded_power_series (d N : ℕ) (hd : d ≤ N) (x y : R3) :
    P d x y = ∑ c ∈ range (N+1),
      (component d c:ℝ) * (R x * R y)^((d-c)/2) * harmonic c x y := by
  rw [expand,Finset.sum_apply]
  calc
    _ = ∑ k ∈ range (d/2+1), ∑ c ∈ range (N+1),
        if d-2*k = c then Z k (d-2*k) x y else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [sum_eq_single (d-2*k)]
      · simp
      · intro c _ h
        exact if_neg (Ne.symm h)
      · intro h
        rw [mem_range] at h
        omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : c ≤ d ∧ c%2 = d%2
      · have he : d-2*((d-c)/2) = c := by omega
        rw [sum_eq_single ((d-c)/2)]
        · rw [he,if_pos rfl,component,if_pos hc,sphBeta_cast,Z_apply,mul_pow]
          ring
        · intro k hk hne
          rw [mem_range] at hk
          exact if_neg (by omega)
        · intro h
          rw [mem_range] at h
          omega
      · rw [component,if_neg hc,Rat.cast_zero,zero_mul,zero_mul]
        refine sum_eq_zero fun k hk => ?_
        rw [mem_range] at hk
        exact if_neg (by omega)

private theorem product_term (a b i j : ℕ) (hi : i ∈ range (a/2+1))
    (hj : j ∈ range (b/2+1)) (x y : R3) :
    ((sphTrace a i:ℝ) * (R x * R y)^i * P (a-2*i) x y) *
      ((sphTrace b j:ℝ) * (R x * R y)^j * P (b-2*j) x y) =
    ∑ c ∈ range (a+b+1),
      (tracePair a b c i j:ℝ) * (R x * R y)^((a+b-c)/2) * harmonic c x y := by
  rw [mem_range] at hi hj
  let m := a-2*i
  let n := b-2*j
  have hm : m+2*i = a := by unfold m; omega
  have hn : n+2*j = b := by unfold n; omega
  calc
    _ = ((sphTrace a i:ℝ) * sphTrace b j * (R x * R y)^(i+j)) *
        (P m x y * P n x y) := by
      rw [pow_add]
      unfold m n
      ring
    _ = _ := by
      rw [power_mul,expanded_power_series (m+n) (a+b) (by omega),mul_sum,mul_sum]
      refine sum_congr rfl fun c _ => ?_
      unfold tracePair
      dsimp only
      by_cases hc : c ≤ m+n ∧ c%2 = (m+n)%2
      · have he : (a+b-c)/2 = i+j + ((m+n-c)/2) := by omega
        rw [component,if_pos hc,if_pos hc,he,pow_add (R x * R y) (i+j)]
        simp only [Rat.cast_mul]
        ring
      · rw [component,if_neg hc,if_neg hc]
        simp

theorem sph_product (a b : ℕ) (x y : R3) :
    harmonic a x y * harmonic b x y =
      ∑ c ∈ range (a+b+1), (sphMul a b c:ℝ) *
        (R x * R y)^((a+b-c)/2) * harmonic c x y := by
  rw [sph_harmonic_trace a x y,sph_harmonic_trace b x y,sum_mul_sum]
  simp only [sphMul_sum,Rat.cast_sum,sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext i
    rw [sum_comm]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => product_term a b i j hi hj x y

end Strichartz.Free.Gauss.Zonal
