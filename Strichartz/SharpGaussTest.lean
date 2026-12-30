module

public import Strichartz.SharpGaussLevel
import all Strichartz.SharpGaussLevel
public import Strichartz.SharpGaussCubic
import all Strichartz.SharpGaussCubic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # What the two mixed moments imply at an approximate optimum -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

variable {f g : H} {c s : ℝ}

theorem Closest.moments (a : Closest f g c s) (hs : 0 < s) (b : Mixed f g c s) :
    Moments f g c s :=
  ⟨purePower_vanish a.gauss a.ip,b.1,
    fun h => cubic_of_second a.unit a.gauss a.real_ip a.scale hs (b.1 h), b.2⟩

theorem Closest.estimate (a : Closest f g c s) (hu : s ≤ 809/191)
    (hd : value J-J f ≤ value J/10^14) (hb : 0 < s → Mixed f g c s) :
    value J - constant ≤ 180000*(value J-J f) ∧
    value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f) := by
  have hp := law.value_pos
  have hmax := law.le_value a.unit
  have hc : 1 ≤ c := by nlinarith only [a.scale,a.nonneg,a.pos]
  have ht : 1-‖⟪f,g⟫_ℂ‖ ≤ s := by
    have hr : ‖⟪f,g⟫_ℂ‖ ≤ 1 := by
      simpa only [a.unit,a.gauss.unit,mul_one] using norm_inner_le_norm (𝕜 := ℂ) f g
    nlinarith only [a.norm_ip,hc,a.scale,sq_nonneg (c-1),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr)]
  suffices value J - constant ≤ 180000*(value J-J f) ∧
      value J*s ≤ 676*(value J-J f) from
    ⟨this.1,(mul_le_mul_of_nonneg_left ht hp.le).trans this.2⟩
  rcases a.nonneg.eq_or_lt with h|h
  · have hv : J f = constant := by rw [a.eq_zero h.symm,a.gauss.value_eq]
    rw [← h]
    constructor <;> linarith only [hmax,hv]
  exact (a.moments h (hb h)).close a.gauss a.pos.le h.le hu a.scale a.unit a.real_ip hd

/-- The unresolved mixed-moment comparison, only for positive residuals. -/
def Test (f : H) : Prop :=
  ∀ (g : H) (c s : ℝ), Closest f g c s → 0 < s → s ≤ 809/191 → Mixed f g c s

theorem estimate (hf : ‖f‖ = 1) (hl : Large f) (hd : value J-J f ≤ value J/10^14)
    (ht : Test f) :
    value J - constant ≤ 180000*(value J-J f) ∧
    ∃ g : H, Gaussian g ∧ value J*(1-‖⟪f,g⟫_ℂ‖) ≤ 676*(value J-J f) := by
  obtain ⟨g,c,s,a,hu⟩ := closest_at_level hf hl
  have hb := a.estimate hu hd fun hs => ht _ _ _ a hs hu
  exact ⟨hb.1,g,a.gauss,hb.2⟩

end Strichartz.Free.Gauss
