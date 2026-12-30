module

public import Strichartz.PlanarMixedDerivative
import all Strichartz.PlanarMixedDerivative

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The source term in the ground-state first variation is in L^(3/2)
for arbitrary planar L² data. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.LineScalar
open Lens Variational MixedDerivative
set_option maxHeartbeats 1400000

def groundSource (p q : PlaneH) (t : ℝ) :=
  ∫ x, ‖planeRep p (t,x)‖^(4/3:ℝ)*(star (planeRep p (t,x))*planeRep q (t,x)).re

theorem source_slope (p q : PlaneH) (t : ℝ) :
    groundSource p q t=(3/10:ℝ)*sectionSlope (ν:=volume) (planeRep p) (planeRep q) 0 t := by
  simp only [groundSource,sectionSlope,MixedDerivative.slope,Complex.real_smul,
    Complex.ofReal_zero,zero_mul,add_zero]
  simp_rw [mul_assoc (10/3:ℝ)]
  rw [integral_const_mul]
  ring

theorem source_measurable (p q : PlaneH) : Measurable (groundSource p q) := by
  simp only [funext (source_slope p q)]
  exact measurable_const.mul (sectionSlope_measurable (planeRep_measurable p) (planeRep_measurable q) 0)

theorem source_power_integrable (p q : PlaneH) :
    Integrable (fun t => (max (groundSource p q t) 0)^(3/2:ℝ)) := by
  obtain ⟨he,hE⟩ := mixed_envelope_integrable (planeRep_measurable p) (planeRep_measurable q)
    (spatial_integrable_ae p) (spatial_integrable_ae q) (density_integrable p) (density_integrable q)
  refine hE.mono' (((source_measurable p q).max measurable_const).pow_const (3/2:ℝ)).aestronglyMeasurable ?_
  filter_upwards [he] with t ht
  have hB := (spatial_bounds ((planeRep_measurable p).comp measurable_prodMk_left)
    ((planeRep_measurable q).comp measurable_prodMk_left) ht (r:=0) (by norm_num)).2.2
  have hD : 0 ≤ sectionEnvelope (ν:=volume) (planeRep p) (planeRep q) t :=
    integral_nonneg fun _ => by unfold envelope; positivity
  have hS : ‖groundSource p q t‖ ≤ sectionEnvelope (ν:=volume) (planeRep p) (planeRep q) t := by
    rw [source_slope,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3/10)]
    change (3/10:ℝ)*‖sectionSlope (ν:=volume) (planeRep p) (planeRep q) 0 t‖ ≤ _
    change ‖sectionSlope (ν:=volume) (planeRep p) (planeRep q) 0 t‖ ≤ (10/3:ℝ)*sectionEnvelope (ν:=volume) (planeRep p) (planeRep q) t at hB
    linarith only [hB]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact Real.rpow_le_rpow (le_max_right _ _)
    (max_le ((le_abs_self _).trans hS) hD) (by norm_num)

def sourceHeight (p q : PlaneH) :=
  ((∫ t, (max (groundSource p q t) 0)^(3/2:ℝ))/constant)^(2/3:ℝ)

theorem sourceHeight_nonneg (p q : PlaneH) : 0 ≤ sourceHeight p q := by
  unfold sourceHeight
  exact Real.rpow_nonneg (div_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (le_max_right _ _) _) constant_pos.le) _

end Strichartz.Free.LineScalar
