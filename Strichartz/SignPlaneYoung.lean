module

public import Strichartz.SignPlaneMatrix
import all Strichartz.SignPlaneMatrix
public import Strichartz.PlaneCases
import all Strichartz.PlaneCases

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Young's inequality for the signed projection, in physical coordinates.
The free scale function r absorbs the change of variables to the oscillator. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Projection.Schur
open Free Lens

private theorem cube_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : z^3 ≤ 27/4 * x * y^2) : z ≤ x + y := by
  have hu : z^3 ≤ (x+y)^3 := by
    linarith only [hz,show 0 ≤ (2*x-y)^2*(x+4*y) by positivity]
  by_contra! h
  exact (not_lt.mpr hu) (pow_lt_pow_left₀ h (by positivity) (by decide))

private theorem coeff_bound :
    1 ≤ 27/4 * (constant*(s * 2 * (193/100))) *
      (constant * (m * 2 * (307/200) * √2))^2 := by
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Gauss.Line.constant_square]
  have hk : 232379/1000000 ≤ constant := by
    apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
    rw [Gauss.Line.constant_square]
    norm_num
  unfold s m
  linarith only [hk]

variable {Ω : Type*}

def M (r : Ω → ℝ) (h x : Ω → ℂ) (z : Ω) :=
  2 * (307/200) * √2 * r z * ‖h z‖^2 * ‖x z‖^2
def B (r : Ω → ℝ) (x : Ω → ℂ) (z : Ω) :=
  2 * (193/100) / (r z)^2 * ‖x z‖^2

theorem point_young {r : Ω → ℝ} (h x : Ω → ℂ) {z : Ω} (hr : 0 < r z) :
    ‖h z‖^(4/3:ℝ) * ‖x z‖^2 ≤ constant * (m * M r h x z + s * B r x z) := by
  have hp := constant_pos
  have hx := m_pos
  have hs : 0 < s := by norm_num [s]
  have h₁ : ‖h z‖^(4/3:ℝ) ≤ constant*(s * 2 * (193/100)) / (r z)^2 +
      constant * (m * 2 * (307/200) * √2) * (r z * ‖h z‖^2) := by
    apply cube_bound (by positivity) (by positivity)
    rw [← Real.rpow_mul_natCast (norm_nonneg _),
      show (4/3:ℝ)*↑(3:ℕ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
    refine (le_mul_of_one_le_left (by positivity : 0 ≤ ‖h z‖ ^ 4) coeff_bound).trans_eq ?_
    field_simp
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  unfold M B
  ring

variable [MeasurableSpace Ω]

theorem young {μ : Measure Ω} {r : Ω → ℝ} {h x : Ω → ℂ} (hr : ∀ z, 0 < r z)
    (hm : Integrable (M r h x) μ) (hb : Integrable (B r x) μ) :
    (∫ z, ‖h z‖^(4/3:ℝ) * ‖x z‖^2 ∂μ) ≤
      constant * (m * (∫ z, M r h x z ∂μ) + s * (∫ z, B r x z ∂μ)) := by
  have h₁ := hm.const_mul m
  have h₂ := hb.const_mul s
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun z => by dsimp; positivity)
    ((h₁.add h₂).const_mul constant)
    (Filter.Eventually.of_forall fun z => point_young h x (hr z))).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add h₁ h₂,integral_const_mul,integral_const_mul]
end Strichartz.Projection.Schur
