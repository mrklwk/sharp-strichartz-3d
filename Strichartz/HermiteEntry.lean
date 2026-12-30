module

public import Strichartz.HermiteConvolution
import all Strichartz.HermiteConvolution

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact column entries after squaring, and the resulting scalar test
for a retained block. The column used here is the sum of the two endpoint
columns, without normalizing their sum to unit length. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite
open Finset Real
open scoped Classical

theorem R_product (n i r : ℕ) (hr : r ≤ n) :
    R n i r * R n 0 r = K n i r * √(n.choose i:ℝ) / 2^n := by
  have hc := Nat.choose_pos hr
  simp only [R,K_first,Nat.choose_zero_right,Nat.cast_one,sqrt_one,mul_one,
    div_mul_div_comm,← sq,sq_sqrt (by positivity : (0:ℝ) ≤ 2^n * n.choose r)]
  field_simp

theorem column_eq (a b : ℕ) (hn : (a,b) ≠ (0,0)) (i : Index) (hi : i ∈ box a b) :
    column a b i =
      2 * (√(a.choose i.1:ℝ) * √(b.choose i.2:ℝ)) / 2^(a+b) *
        ((-1)^i.2 * K (a+b) (i.1+i.2) b) := by
  simp only [box,mem_product,mem_range] at hi
  rw [← K_conv _ _ _ _ (Nat.le_of_lt_succ hi.1) (Nat.le_of_lt_succ hi.2),
    mul_sum,column,applyZ]
  apply sum_congr rfl
  intro r hr
  have hm := le_min_iff.mp (mem_range_succ_iff.mp hr)
  rw [adj_edge a b hn,Z,Z,mul_left_comm _ (2:ℝ),mul_mul_mul_comm (R a i.1 r),
    R_product _ _ _ hm.1,R_product _ _ _ hm.2,pow_add]
  ring

def entrySq (a b : ℕ) (i : Index) :=
  4 * (a.choose i.1:ℝ) * b.choose i.2 * K (a+b) (i.1+i.2) b ^ 2 / 4^(a+b)

theorem column_sq (a b : ℕ) (hn : (a,b) ≠ (0,0)) (i : Index) (hi : i ∈ box a b) :
    column a b i ^ 2 = entrySq a b i := by
  have hc : ((-1:ℝ)^i.2)^2 = 1 := by rw [← pow_mul,Nat.mul_comm i.2 2,pow_mul]; norm_num
  have hp : ((2:ℝ)^(a+b))^2 = 4^(a+b) := by rw [← pow_mul,Nat.mul_comm (a+b) 2,pow_mul]; norm_num
  rw [column_eq a b hn i hi,entrySq]
  simp only [div_pow,mul_pow,hc,hp,sq_sqrt (Nat.cast_nonneg _)]
  ring

namespace Row
variable (r : Row) (a b : ℕ)

def reciprocal (i : Index) :=
  if interiorRow a b i then entrySq a b i / r.interior i (other a b i) else 0

def ScalarTest := r.Positive a b ∧ 0 ≤ r.z (a,b) ∧ p (a+b) b < 1 ∧
  r.z (a,b)*(1-p (a+b) b + (∑ i ∈ box a b, r.reciprocal a b i)/2) ≤ (1-p (a+b) b)^2

theorem scalar_implies_column (hn : (a,b) ≠ (0,0)) (hs : r.ScalarTest a b) :
    r.ColumnTest a b := by
  obtain ⟨hp,hz,hh,hs⟩ := hs
  refine ⟨hp,r.z (a,b)/(1-p (a+b) b),?_⟩
  have h : ∑ i ∈ box a b, r.tariff a b i = ∑ i ∈ box a b, r.reciprocal a b i := by
    refine sum_congr rfl fun i hi => ?_
    rw [tariff,reciprocal,column_sq a b hn i hi]
  rw [h]
  have h₀ := sub_pos.mpr hh
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hs hz]

end Row
end Strichartz.Free.Stability.Hermite
