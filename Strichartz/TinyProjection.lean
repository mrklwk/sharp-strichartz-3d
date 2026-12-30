module

public import Strichartz.TinyScale
import all Strichartz.TinyScale

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact rational form of the squared projection norm. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000


def form (a b : ℕ) (v : Index → ℂ) (M : Index → Index → ℚ) :=
  ∑ i ∈ box a b, ∑ k ∈ box a b, (conj (v i) * v k).re * (M i k:ℝ)

theorem form_sub (a b : ℕ) (v : Index → ℂ) (M N : Index → Index → ℚ) :
    form a b v (fun i k => M i k - N i k) = form a b v M - form a b v N := by
  simp only [form,Rat.cast_sub,mul_sub,sum_sub_distrib]

theorem scale_Z (a b : ℕ) (f : Index → ℂ) (i : Index) (r : ℕ) :
    (Z a b i r:ℂ) * square f a b i =
      (Zs a b i r:ℂ) * square (u f) a b i := by
  simp only [Zs,square,Complex.ofReal_mul]
  rw [mul_assoc (Z a b i r:ℂ),mul_mul_mul_comm (scale i : ℂ),scale_u,scale_u]

theorem projection (a b : ℕ) (f : Index → ℂ) :
    projected a b (square f a b) = form a b (square (u f) a b) (P a b) := by
  simp only [projected,form,scale_Z,←norm_sq_re,map_sum,sum_mul_sum,Complex.re_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [P_eq a b i k hi hk,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp [map_mul,Complex.mul_re,Complex.mul_im]
  ring

def D (r : Row) (a b : ℕ) (i : Index) : ℚ :=
  if (a,b)=(0,0) then 1 else
  if i=(0,0) ∨ i=(a,b) then 1-r.zq a b else 1+r.iq i (other a b i)

def diag (r : Row) (a b : ℕ) (i k : Index) : ℚ :=
  if k=i then D r a b i * fac i * fac (other a b i) else 0

theorem form_diag (r : Row) (a b : ℕ) (f : Index → ℂ) :
    form a b (square (u f) a b) (diag r a b) =
      ∑ i ∈ box a b, (D r a b i:ℝ) * ‖square f a b i‖^2 := by
  refine sum_congr rfl fun i hi => ?_
  simp only [diag,apply_ite Rat.cast,Rat.cast_zero,mul_ite,mul_zero,sum_ite_eq',
    if_pos hi,norm_sq_re,square,norm_mul,mul_pow,Rat.cast_mul,Rat.cast_natCast]
  rw [←norm_u f i,←norm_u f (other a b i)]
  ring

end Strichartz.Free.Stability.Hermite.Squares
