module

public import Strichartz.PolarCoord
import all Strichartz.PolarCoord

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The joint measure of momentum and energy
Use orthonormal coordinates consisting of a center s and a relative
displacement z. The pushforward of area by the squared radius is
constant on the positive half-line. A shear and two dilations supply
the full spacetime density.
-/
noncomputable section
open MeasureTheory Real Set Module
open scoped ENNReal
namespace Strichartz.Free.Polar
open Lens

theorem radial_preserving : MeasurePreserving (fun z : Plane₂ => ‖z‖^2) volume energy := by
  have h : MeasurePreserving ((fun z : Plane₂ => ‖z‖^2) ∘ point) (energy.prod angle) energy := by
    refine (measurePreserving_fst (μ := energy) (ν := angle)).congr
      ((measurable_id.norm.pow_const (2:ℕ)).comp continuous_point.measurable) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae energy_pos] with z hz
    exact (norm_sq (le_of_lt hz) z.2).symm
  have hm := h.map_of_comp (by fun_prop) continuous_point.measurable
  rwa [preserving.map_eq] at hm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def domain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (a : ℝ) :
    Set (WithLp 2 (E × ℝ)) :=
  {z | ‖a⁻¹ • z.fst‖^2 < (-2*π)⁻¹ * z.snd}

omit [FiniteDimensional ℝ E] in
theorem measurable_domain (a : ℝ) : MeasurableSet (domain E a) := by
  unfold domain
  exact measurableSet_lt (by fun_prop) (by fun_prop)

def push (a : ℝ) (p : E × ℝ) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (a • p.1, -2*π*(‖p.1‖^2+p.2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem push_domain {a : ℝ} (ha : 0 < a) :
    (push a) ⁻¹' (domain E a) = univ ×ˢ Ioi (0 : ℝ) := by
  ext p
  have hn : -2*π ≠ 0 := mul_ne_zero (by norm_num) pi_pos.ne'
  change ‖a⁻¹ • a • p.1‖^2 < (-2*π)⁻¹*(-2*π*(‖p.1‖^2+p.2)) ↔
    p.1 ∈ (univ : Set E) ∧ 0 < p.2
  rw [inv_smul_smul₀ ha.ne',inv_mul_cancel_left₀ hn]
  simp

private theorem right_smul (ν : Measure ℝ) [SigmaFinite ν] (c : ℝ) :
    (volume : Measure E).prod (ENNReal.ofReal c • ν) =
      ENNReal.ofReal c • (volume.prod ν) := by
  letI : SigmaFinite (ENNReal.ofReal c • ν) := by
    change SigmaFinite (Real.toNNReal c • ν)
    infer_instance
  rw [← Measure.prod_swap,Measure.prod_smul_left,Measure.map_smul _ measurable_swap.aemeasurable,Measure.prod_swap]

theorem push_volume {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (push a : E × ℝ → _)
      volume (ENNReal.ofReal ((a^finrank ℝ E)⁻¹*(2*π)⁻¹) • volume) := by
  have hs : MeasurePreserving (fun p : E × ℝ => (p.1,‖p.1‖^2+p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure E)).skew_product
      (g := fun x y => ‖x‖^2+y) (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun x => (measurePreserving_add_left volume (‖x‖^2)).map_eq)
  have hx : MeasurePreserving (fun x : E => a • x) volume
      (ENNReal.ofReal (a^finrank ℝ E)⁻¹ • volume) := by
    refine ⟨by fun_prop,?_⟩
    rw [Measure.map_addHaar_smul volume ha.ne',abs_of_pos (by positivity)]
  have hy : MeasurePreserving (fun y : ℝ => -2*π*y) volume
      (ENNReal.ofReal (2*π)⁻¹ • volume) := by
    have hn : -2*π ≠ 0 := mul_ne_zero (by norm_num) pi_pos.ne'
    refine ⟨by fun_prop,?_⟩
    change Measure.map (fun y : ℝ => (-2*π) • y) volume = _
    rw [Measure.map_addHaar_smul volume hn,finrank_self,pow_one,abs_inv,neg_mul,
      abs_neg,abs_of_pos (by positivity)]
  have hd := hx.prod hy
  rw [Measure.prod_smul_left,right_smul,← Measure.volume_eq_prod,
    smul_smul,← ENNReal.ofReal_mul (by positivity)] at hd
  have hj := WithLp.volume_preserving_toLp E ℝ
  have h := hd.comp hs
  have he := congrArg (Measure.map (WithLp.toLp 2 : E × ℝ → _)) h.map_eq
  rw [Measure.map_map hj.measurable h.measurable,Measure.map_smul _ hj.measurable.aemeasurable,hj.map_eq] at he
  exact ⟨hj.measurable.comp h.measurable,he⟩

theorem push_energy {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (push a : E × ℝ → _) ((volume : Measure E).prod energy)
      (ENNReal.ofReal (1/(2*a^finrank ℝ E)) • volume.restrict (domain E a)) := by
  have hd := push_volume (E := E) ha
  refine ⟨hd.measurable,?_⟩
  have hrestrict : (volume : Measure E).prod ((volume : Measure ℝ).restrict (Ioi 0)) =
      volume.restrict (univ ×ˢ Ioi 0) := by
    simpa only [Measure.restrict_univ,Measure.volume_eq_prod] using
      (Measure.prod_restrict (μ := (volume : Measure E)) (ν := (volume : Measure ℝ))
        (univ : Set E) (Ioi 0))
  rw [energy,right_smul,hrestrict,← push_domain ha,Measure.map_smul _ hd.measurable.aemeasurable,
    ← Measure.restrict_map hd.measurable (measurable_domain a),hd.map_eq,
    Measure.restrict_smul,smul_smul,← ENNReal.ofReal_mul pi_pos.le]
  have he : π*((a^finrank ℝ E)⁻¹*(2*π)⁻¹) = 1/(2*a^finrank ℝ E) := by
    field_simp
  rw [he]

end Strichartz.Free.Polar
