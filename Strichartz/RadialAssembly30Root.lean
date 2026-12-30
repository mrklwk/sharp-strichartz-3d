module

public import Strichartz.RadialAssembly30Data
import all Strichartz.RadialAssembly30Data

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! A polynomial proof of the affine lower bound for (1+t²)^(1/3)
used by the finite time intervals. No approximate cube root is assumed. -/
noncomputable section
open Real
namespace Strichartz.Free.TwoArcs

theorem cube_root_affine_lower {t c Z y : ℝ}
    (ht : 0≤t) (ht1 : t≤1) (hc : 0≤c) (hc1 : c≤1)
    (hZ : 0<Z) (hZ3 : Z^3=1+c^2) (hy : 0≤y) (hy3 : y^3=1+t^2) :
    Z+2*c*(t-c)/(3*Z^2)≤y := by
  let q := Z+2*c*(t-c)/(3*Z^2)
  have hc4 : c^4≤1 := pow_le_one₀ hc hc1
  have hc3 : c^3≤1 := pow_le_one₀ hc hc1
  have hct : c^3*t≤1 := (mul_le_mul hc3 ht1 ht (by norm_num : (0:ℝ)≤1)).trans_eq (by ring)
  have hN : 0≤27+18*c^2-c^4-8*c^3*t := by nlinarith [sq_nonneg c]
  have hR := mul_nonneg (sq_nonneg (t-c)) hN
  have hpoly : (3*(1+c^2)+2*c*(t-c))^3≤(1+t^2)*(27*(1+c^2)^2) := by
    nlinarith only [hR]
  have hq : q=(3*(1+c^2)+2*c*(t-c))/(3*Z^2) := by
    dsimp only [q]
    rw [←hZ3]
    field_simp
    <;> ring
  have hq3 : q^3≤y^3 := by
    rw [hq,div_pow,hy3]
    apply (div_le_iff₀ (by positivity : 0<(3*Z^2)^3)).mpr
    have hd : (3*Z^2)^3=27*(1+c^2)^2 := by
      rw [mul_pow,←pow_mul,show (2:ℕ)*3=3*2 by norm_num,pow_mul,hZ3]
      norm_num
    rw [hd]
    exact hpoly
  by_cases hq0 : 0≤q
  · exact (pow_le_pow_iff_left₀ hq0 hy (by decide : (3:ℕ)≠0)).mp hq3
  · exact (le_of_not_ge hq0).trans hy

end Strichartz.Free.TwoArcs
