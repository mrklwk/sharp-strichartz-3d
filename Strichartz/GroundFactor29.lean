module

public import Strichartz.GroundSpatial29
import all Strichartz.GroundSpatial29

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Exact pointwise normalization of the actual ground-source integrand.
The Gaussian ratio is used only where its denominator is nonzero. -/
noncomputable section
open scoped ComplexConjugate
namespace Strichartz.LineVariation

theorem source_factor {b s : ℝ} (hb : 0≤b) (G H : ℂ) (hG : G≠0) :
    let A := (b:ℂ)*G+(b:ℂ)*(Real.sqrt s:ℂ)*H
    ‖A‖^(4/3:ℝ)*(conj A*G).re =
      b^(7/3:ℝ)*‖G‖^(10/3:ℝ)*sourceIntegrand s (H/G) := by
  let W : ℂ := 1+(Real.sqrt s:ℂ)*(H/G)
  have he : (b:ℂ)*G+(b:ℂ)*(Real.sqrt s:ℂ)*H=(b:ℂ)*G*W := by
    dsimp only [W]
    field_simp
  have hr : (conj ((b:ℂ)*G*W)*G).re=b*‖G‖^2*W.re := by
    have hx : conj ((b:ℂ)*G*W)*G=((b*‖G‖^2:ℝ):ℂ)*conj W := by
      rw [map_mul,map_mul,Complex.conj_ofReal]
      push_cast
      rw [show (b:ℂ)*conj G*conj W*G=(b:ℂ)*(conj G*G)*conj W by ring,
        Complex.conj_mul']
    rw [hx,Complex.re_ofReal_mul,Complex.conj_re]
  have hl : b^(4/3:ℝ)*b=b^(7/3:ℝ) := by
    conv_lhs => arg 2; rw [←Real.rpow_one b]
    rw [←Real.rpow_add_of_nonneg hb (by norm_num) (by norm_num)]
    norm_num
  have hg : ‖G‖^(4/3:ℝ)*‖G‖^2=‖G‖^(10/3:ℝ) := by
    rw [←Real.rpow_two,←Real.rpow_add_of_nonneg (norm_nonneg G) (by norm_num) (by norm_num)]
    norm_num
  change ‖(b:ℂ)*G+(b:ℂ)*(Real.sqrt s:ℂ)*H‖^(4/3:ℝ)*
    (conj ((b:ℂ)*G+(b:ℂ)*(Real.sqrt s:ℂ)*H)*G).re=_
  rw [he,hr,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb,
    Real.mul_rpow (mul_nonneg hb (norm_nonneg G)) (norm_nonneg W),
    Real.mul_rpow hb (norm_nonneg G)]
  have hw : W.re=1+((Real.sqrt s:ℂ)*(H/G)).re := by simp [W]
  calc
    _ = (b^(4/3:ℝ)*b)*(‖G‖^(4/3:ℝ)*‖G‖^2)*(W.re*‖W‖^(4/3:ℝ)) := by ring
    _ = _ := by rw [hl,hg,hw]; rfl

theorem source_curve_factor {z : ℝ} (hz : 0≤z) (hz1 : z<1)
    (G H : ℂ) (hG : G≠0) :
    let A := (Real.sqrt (1-z):ℂ)*G+(Real.sqrt z:ℂ)*H
    ‖A‖^(4/3:ℝ)*(conj A*G).re =
      (1-z)^(7/6:ℝ)*‖G‖^(10/3:ℝ)*sourceIntegrand (z/(1-z)) (H/G) := by
  have hs : 0<1-z := sub_pos.mpr hz1
  have hsqrt : Real.sqrt (1-z)*Real.sqrt (z/(1-z))=Real.sqrt z := by
    rw [Real.sqrt_div hz]
    field_simp
  have hp : (Real.sqrt (1-z))^(7/3:ℝ)=(1-z)^(7/6:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hs.le]
    norm_num
  have hh := source_factor (Real.sqrt_nonneg (1-z)) (s:=z/(1-z)) G H hG
  dsimp only at hh ⊢
  rw [hp,←Complex.ofReal_mul,hsqrt] at hh
  exact hh

end Strichartz.LineVariation
