module

public import Strichartz.LensChange
import all Strichartz.LensChange
public import Mathlib.Analysis.Complex.CauchyIntegral
import all Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Holomorphic averaging on the two halves of the lens circle -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Gauss
open Lens

def diskPoint (θ : ℝ) : ℂ := circleMap 0 1 (-θ)

private theorem full_mean {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∫ θ in (0:ℝ)..2*π, F (circleMap 0 1 θ)) = (2*π:ℂ) * F 0 := by
  have h := hF.differentiableOn.circleIntegral_sub_inv_smul
    (c := 0) (R := 1) (w := 0) (by simp)
  have hs (θ : ℝ) : deriv (circleMap 0 1) θ •
      ((circleMap 0 1 θ - 0)⁻¹ • F (circleMap 0 1 θ)) =
      Complex.I * F (circleMap 0 1 θ) := by
    have hn : circleMap 0 1 θ ≠ 0 := by simp [circleMap_zero]
    rw [deriv_circleMap,sub_zero,smul_eq_mul,smul_eq_mul]
    field_simp
  unfold circleIntegral at h
  simp only [hs] at h
  erw [intervalIntegral.integral_const_mul Complex.I (fun θ => F (circleMap 0 1 θ))] at h
  rw [smul_eq_mul] at h
  apply mul_left_cancel₀ Complex.I_ne_zero
  refine h.trans ?_
  ring

theorem half_mean {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∫ θ in window, F (diskPoint θ)) + (∫ θ in window, F (-diskPoint θ)) =
      (2*π:ℂ)*F 0 := by
  let G := fun θ => F (circleMap 0 1 θ)
  have hp : Function.Periodic G (2*π) := (periodic_circleMap 0 1).comp F
  have hc : Continuous G := hF.continuous.comp (continuous_circleMap _ _)
  have hl : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have hr := hp.intervalIntegral_add_eq (-(π/2)) 0
  rw [zero_add,show -(π/2)+2*π = π/2+π by ring,← intervalIntegral.integral_add_adjacent_intervals
    (b := π/2) (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)] at hr
  have he (θ : ℝ) : F (-diskPoint θ) = G (-θ + π) := by
    simp [diskPoint,G,circleMap_zero,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  simp_rw [he]
  rw [window,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hl,← intervalIntegral.integral_of_le hl]
  change (∫ θ in -(π/2)..π/2, G (-θ)) + (∫ θ in -(π/2)..π/2, G (-θ + π)) = _
  rw [intervalIntegral.integral_comp_neg G,
    intervalIntegral.integral_comp_neg (fun u => G (u+π)),neg_neg,
    intervalIntegral.integral_comp_add_right,show -(π/2)+π = π/2 by ring,hr]
  exact full_mean hF

theorem half_mean_re {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    (∫ θ in window, (F (diskPoint θ)).re) + (∫ θ in window, (F (-diskPoint θ)).re) =
      2*π*(F 0).re := by
  have hc : Continuous diskPoint := (continuous_circleMap 0 1).comp continuous_id.neg
  have ha : IntegrableOn (fun θ => F (diskPoint θ)) window :=
    (hF.continuous.comp hc).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hb : IntegrableOn (fun θ => F (-diskPoint θ)) window :=
    (hF.continuous.comp hc.neg).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have ha' : (∫ θ in window, (F (diskPoint θ)).re) = (∫ θ in window, F (diskPoint θ)).re := integral_re ha
  have hb' : (∫ θ in window, (F (-diskPoint θ)).re) = (∫ θ in window, F (-diskPoint θ)).re := integral_re hb
  rw [ha',hb',← Complex.add_re,half_mean hF]
  simp

end Strichartz.Free.Gauss
