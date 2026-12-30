module

public import Strichartz.SixLeadAlgebra
import all Strichartz.SixLeadAlgebra

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Leading terms of the two coordinates after removing one slot -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six.Lead

def W (k : ℕ) : Fn := fun z => zeta (z.2 - momentum z.1).ofLp.1 / k
def B (k : ℕ) : Fn := fun z => conj (W k z)
def S (k : ℕ) : Fn := fun z => 2*(↑(coord k (z.2-momentum z.1)).2:ℂ)
def E : Fn := fun z => (↑(energy (z.2-momentum z.1)):ℂ)

theorem W_top (k : ℕ) : Top 1 0 (-1/(k:ℂ)) (W k) := by
  unfold Top
  have hf : Measurable (fun M : Phase => zeta M.ofLp.1 / k) := by unfold zeta; fun_prop
  convert low_const (d := 1+0) (by decide) hf using 1
  funext z
  simp [W,Z,zeta,momentum]
  ring

theorem B_top (k : ℕ) : Top 0 1 (-1/(k:ℂ)) (B k) := by
  unfold Top
  have hf : Measurable (fun M : Phase => conj (zeta M.ofLp.1 / k)) := by
    unfold zeta; fun_prop
  convert low_const (d := 0+1) (by decide) hf using 1
  funext z
  simp [B,W,Z,zeta,momentum]
  ring

theorem normz (x : Plane₂) : zeta x * conj (zeta x) = (↑‖x‖:ℂ)^2 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_zeta,Complex.ofReal_pow]

theorem E_top : Top 1 1 (-1) E := by
  unfold Top
  have hf : Measurable (fun M : Phase => (energy M:ℂ)) := by unfold energy; fun_prop
  convert low_const (d := 1+1) (by decide) hf using 1
  funext z
  have hs : energy (z.2-momentum z.1) = energy z.2 - ‖z.1‖^2 := by
    have h := energy_add z.1 (z.2-momentum z.1)
    rw [add_sub_cancel] at h
    linarith
  simp only [E,Z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hs,Complex.ofReal_sub,
    Complex.ofReal_pow,pow_one,normz]
  ring

theorem coord_eq (k : ℕ) (M : Phase) :
    2*(↑(coord k M).2:ℂ) = energy M - (↑‖M.ofLp.1‖:ℂ)^2 / k := by
  have hs : 2*(coord k M).2 = energy M - ‖M.ofLp.1‖^2 / k := by
    change 2*((energy M - ‖(Real.sqrt (k:ℝ))⁻¹ • M.ofLp.1‖^2)/2) = _
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    ring
  exact_mod_cast hs

theorem S_eq (k : ℕ) (hk : 2 ≤ k) : S k = E + (-(k:ℂ)) • (W k * B k) := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  funext z
  simp only [S,coord_eq,E,W,B,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,
    map_div₀,map_natCast]
  rw [div_mul_div_comm,normz]
  field_simp
  ring

theorem S_top (k : ℕ) (hk : 2 ≤ k) : Top 1 1 (-((k:ℂ)+1)/k) (S k) := by
  have hn : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [S_eq k hk]
  convert E_top.add (((W_top k).mul (B_top k)).scale (-(k:ℂ))) using 1
  field_simp
  ring

end Strichartz.Free.Stability.Six.Lead
