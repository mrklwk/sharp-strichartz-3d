module

public import Strichartz.TinyData
import all Strichartz.TinyData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Removing factorial square roots from the low-degree blocks. -/
noncomputable section
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

open Real
def scale (i : Index) := √(fac i : ℝ)
def u (f : Index → ℂ) (i : Index) := f i / (scale i : ℂ)

theorem scale_sq (i : Index) : scale i ^ 2 = (fac i : ℝ) := Real.sq_sqrt (by positivity)
theorem scale_pos (i : Index) : 0 < scale i := by
  have h := fac_pos i
  unfold scale
  positivity

theorem scale_u (f : Index → ℂ) (i : Index) : (scale i : ℂ) * u f i = f i :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (scale_pos i).ne')

theorem norm_u (f : Index → ℂ) (i : Index) :
    (fac i : ℝ) * ‖u f i‖^2 = ‖f i‖^2 := by
  have he := congrArg (fun x : ℂ => ‖x‖^2) (scale_u f i)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _),
    mul_pow,scale_sq] using he

theorem norm_sq_re (z : ℂ) : (conj z * z).re = ‖z‖^2 := by
  rw [Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]

def bin (a b : ℕ) (i : Index) : ℕ := a.choose i.1 * b.choose i.2

theorem bin_fac (a b : ℕ) (i : Index) (hi : i ∈ box a b) :
    bin a b i * (fac i * fac (other a b i)) = fac (a,b) := by
  obtain ⟨ha,hb⟩ := mem_product.mp hi
  have hu := Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp ha)
  have hv := Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hb)
  simp only [bin,fac,other]
  rw [←hu,←hv]
  ring

def kr (a b : ℕ) (i : Index) (r : ℕ) := Kq a i.1 r * Kq b i.2 r
def denom (a b r : ℕ) := ((2:ℚ)^a * a.choose r) * (2^b * b.choose r)

def P (a b : ℕ) (i k : Index) : ℚ :=
  ∑ r ∈ cols a b, (fac (a,b) : ℚ) * kr a b i r * kr a b k r / denom a b r

def Zs (a b : ℕ) (i : Index) (r : ℕ) := Z a b i r * (scale i * scale (other a b i))

theorem Zs_eq (a b : ℕ) (i : Index) (hi : i ∈ box a b) (r : ℕ) :
    Zs a b i r = (kr a b i r:ℝ) * scale (a,b) / √(denom a b r : ℝ) := by
  have hh : scale (a,b) = √(a.choose i.1:ℝ) * √(b.choose i.2:ℝ) *
      (scale i * scale (other a b i)) := by
    unfold scale
    rw [← bin_fac a b i hi,bin]
    simp only [Nat.cast_mul]
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
  simp only [Zs,Z,R,hh,kr,denom,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_natCast,Kq_cast,Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2^a * a.choose r)]
  ring

theorem P_eq (a b : ℕ) (i k : Index) (hi : i ∈ box a b) (hk : k ∈ box a b) :
    (P a b i k:ℝ) = ∑ r ∈ cols a b, Zs a b i r * Zs a b k r := by
  rw [P,Rat.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  have hd : 0 ≤ (denom a b r:ℝ) := by unfold denom; push_cast; positivity
  rw [Zs_eq a b i hi,Zs_eq a b k hk,div_mul_div_comm,←sq,Real.sq_sqrt hd,
    mul_mul_mul_comm,←sq,scale_sq]
  push_cast
  ring

end Strichartz.Free.Stability.Hermite.Squares
