module

public import Strichartz.SphIntMulDefs
import all Strichartz.SphIntMulDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Each division in the angular coefficient is exact. -/
open Finset
namespace Strichartz.Free.Gauss.Zonal
namespace IntMul

theorem traceDen_eq (d n : ℕ) :
    traceDen d n = ∏ k ∈ range n, 4 * ((4*(k+1)+4*(d-2*(k+1))+2)*(k+1)) := by
  induction n with
  | zero => simp [traceDen]
  | succ n ih =>
    rw [prod_range_succ,← ih]
    rfl

theorem betaDen_eq (c n : ℕ) :
    betaDen c n = ∏ k ∈ range n, 4 * ((4*(k+1)+4*c+2)*(k+1)) := by
  induction n with
  | zero => simp [betaDen]
  | succ n ih =>
    rw [prod_range_succ,← ih]
    rfl

theorem traceDen_pos (d n : ℕ) : 0 < traceDen d n := by
  rw [traceDen_eq]
  exact prod_pos fun k _ => by positivity

theorem betaDen_pos (c n : ℕ) : 0 < betaDen c n := by
  rw [betaDen_eq]
  exact prod_pos fun k _ => by positivity

theorem den_pos (a b c i j : ℕ) : 0 < den a b c i j :=
  Nat.mul_pos (Nat.mul_pos (traceDen_pos _ _) (traceDen_pos _ _)) (betaDen_pos _ _)

theorem den_dvd (a b c i j : ℕ) (hi : i ≤ a/2) (hj : j ≤ b/2) :
    den a b c i j ∣ fastDiv a b c := by
  simp only [den,fastDiv,traceDen_eq,betaDen_eq]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (prod_dvd_prod_of_subset _ _ _ (range_mono hi))
    (prod_dvd_prod_of_subset _ _ _ (range_mono hj)))
    (prod_dvd_prod_of_subset _ _ _ (range_mono (by omega)))

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.factorial_succ,← ih]
    rfl

theorem bin_eq (m n : ℕ) : bin m n = Nat.fast_choose (m+n) m := by
  rw [bin,fac_eq,fac_eq,fac_eq,← Nat.choose_eq_fast_choose]
  have hh := Nat.choose_mul_factorial_mul_factorial (show m ≤ m+n by omega)
  rw [Nat.add_sub_cancel_left,mul_assoc] at hh
  exact Nat.div_eq_of_eq_mul_left (by positivity) hh.symm

theorem trace_eval (d n : ℕ) : sphTrace d n = (-1:ℚ)^n / (traceDen d n:ℚ) := by
  rw [traceDen_eq]
  rfl

theorem beta_eval (c n : ℕ) : sphBeta n c = (1:ℚ) / (betaDen c n:ℚ) := by
  rw [betaDen_eq]
  rfl

end IntMul
open IntMul

theorem fastDiv_pos (a b c : ℕ) : 0 < fastDiv a b c :=
  Nat.mul_pos (Nat.mul_pos (traceDen_pos _ _) (traceDen_pos _ _)) (betaDen_pos _ _)

end Strichartz.Free.Gauss.Zonal
