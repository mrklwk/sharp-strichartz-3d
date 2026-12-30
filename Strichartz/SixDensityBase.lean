module

public import Strichartz.SixPower
import all Strichartz.SixPower
public import Strichartz.SixRadial
import all Strichartz.SixRadial

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
A weighted pushforward from a product of planes. Multiplication by the
square root of the density changes the target L² norm to the unweighted one.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six.Radial

variable (p : Pack) {J : p.α → Plane₂ × ℝ} {ρ : ℝ → ℝ}
  (hm : Measurable ρ)
  (hp : ∀ᵐ s ∂halfLine, 0 < ρ s)
  (hJ : MeasurePreserving J p.μ
    (V.prod (halfLine.withDensity (fun s => ENNReal.ofReal (ρ s)))))

include hm hJ in
theorem lift_quasi : Measure.QuasiMeasurePreserving J p.μ (V.prod halfLine) := by
  refine ⟨hJ.measurable.aemeasurable,?_⟩
  rw [hJ.map_eq,prod_withDensity_right hm.ennreal_ofReal]
  exact withDensity_absolutelyContinuous _ _

theorem lift_weight (r : ℝ) (hr : 0 < r) (c : ℂ) :
    (ENNReal.ofReal r).toReal • ‖c‖^2 = ‖(↑√r:ℂ) * c‖^2 := by
  rw [ENNReal.toReal_ofReal hr.le,smul_eq_mul,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hr.le]

include hm hp hJ in
theorem lift_mem_iff {g : Plane₂ × ℝ → ℂ} (hg : Measurable g) :
    MemLp (g ∘ J) 2 p.μ ↔
      MemLp (fun z => (↑√(ρ z.2):ℂ) * g z) 2 (V.prod halfLine) := by
  have hu : Measurable (fun z : Plane₂ × ℝ => (↑√(ρ z.2) : ℂ)) := (hm.comp (measurable_snd : Measurable (@Prod.snd Plane₂ ℝ))).sqrt.complex_ofReal
  have hprod : Measurable (fun z : Plane₂ × ℝ => (↑√(ρ z.2):ℂ) * g z) := by
    simpa only [Pi.mul_def] using hu.mul hg
  rw [memLp_two_iff_integrable_sq_norm (hg.comp hJ.measurable).aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm hprod.aestronglyMeasurable]
  change Integrable ((fun z => ‖g z‖^2) ∘ J) p.μ ↔ _
  rw [hJ.integrable_comp (hg.norm.pow_const 2).aestronglyMeasurable,
    prod_withDensity_right hm.ennreal_ofReal,
    integrable_withDensity_iff_integrable_smul' (show Measurable (fun z : Plane₂ × ℝ => ENNReal.ofReal (ρ z.2)) from hm.ennreal_ofReal.comp measurable_snd)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with z hz
  exact lift_weight _ hz _

include hm hp hJ in
theorem lift_integral {g : Plane₂ × ℝ → ℂ} (hg : Measurable g) :
    (∫ x, ‖g (J x)‖^2 ∂p.μ) =
      ∫ z, ‖(↑√(ρ z.2):ℂ) * g z‖^2 ∂V.prod halfLine := by
  rw [← integral_map hJ.measurable.aemeasurable (hg.norm.pow_const 2).aestronglyMeasurable,
    hJ.map_eq,prod_withDensity_right hm.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z : Plane₂ × ℝ => ENNReal.ofReal (ρ z.2)) from hm.ennreal_ofReal.comp measurable_snd)
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with z hz
  exact lift_weight _ hz _

end Strichartz.Free.Stability.Six
