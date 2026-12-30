module

public import Strichartz.AttainmentDef
import all Strichartz.AttainmentDef
public import Strichartz.FreeProfile
import all Strichartz.FreeProfile
public import Strichartz.FreeGaussian
import all Strichartz.FreeGaussian

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The Gaussian value and the free spacetime norm in Euclidean coordinates -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Strichartz.Free
open Lens

theorem gaussian_profile : Profile gaussian := gaussian_flow_norm

theorem gaussian_example :
    ‖gaussian‖ = 1 ∧ Integrable (fun z => ‖U gaussian z‖^(10/3:ℝ)) ∧
    (∫ z, ‖U gaussian z‖^(10/3:ℝ)) = (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) :=
  ⟨gaussian_profile.unit, gaussian_profile.integrable, gaussian_profile.mass_eq⟩

theorem lower_bound {C : ℝ}
    (bound : ∀ f, (∫ z, ‖U f z‖^(10/3:ℝ)) ≤ C * ‖f‖^(10/3:ℝ)) :
    (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) ≤ C := by
  simpa only [gaussian_example.1,gaussian_example.2.2,Real.one_rpow,mul_one] using bound gaussian

theorem orbit_equality {f : H} (h : Orbit (U f) (U gaussian)) :
    (∫ z, ‖U f z‖^(10/3:ℝ)) = (1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ) :=
  gaussian_profile.orbit h

def q : ℝ≥0∞ := ENNReal.ofReal (10/3 : ℝ)
def candidate : ℝ≥0∞ := ENNReal.ofReal (constant ^ (3/10:ℝ))
def best : ℝ≥0∞ := ⨆ f : {f : H // ‖f‖ = 1}, eLpNorm (rep f) q volume

theorem version (f : H) :
    Measurable (rep f) ∧ ∀ t : ℝ, (fun x => rep f (t,x)) =ᵐ[volume] ⇑(flow t f) :=
  (Strichartz.Space.spacetimeVersion (continuous_flow f)).choose_spec

theorem unique_version {f : H} {u : ℝ × R3 → ℂ} (hm : Measurable u)
    (h : ∀ᵐ t ∂volume, (fun x => u (t,x)) =ᵐ[volume] ⇑(flow t f)) :
    u =ᵐ[volume] rep f := by
  rw [Measure.volume_eq_prod]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm (version f).1)).2 ?_
  filter_upwards [h] with t ht
  exact ht.trans ((version f).2 t).symm

theorem norm_total (f : H) : eLpNorm (rep f) q volume = total (U f) ^ (3/10:ℝ) := by
  have hp := (MeasurePreserving.id (volume : Measure ℝ)).prod coord_volume
  rw [← Measure.volume_eq_prod,← Measure.volume_eq_prod] at hp
  have hm : Measurable (fun z => ENNReal.ofReal (density (rep f z))) := by
    have hh := (version f).1
    unfold density
    fun_prop
  have he : total (U f) = ∫⁻ z, ENNReal.ofReal (density (rep f z)) :=
    hp.lintegral_comp hm
  rw [he,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by unfold q; positivity)
    (by unfold q; finiteness) (version f).1.aestronglyMeasurable,q,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10/3),
    show (1:ℝ)/(10/3) = 3/10 by norm_num]
  simp only [density,← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    (by norm_num : (0:ℝ) ≤ 10/3)]

theorem norm_mass {f : H} (hi : Integrable (fun z => density (U f z))) :
    eLpNorm (rep f) q volume = ENNReal.ofReal ((mass volume (U f)) ^ (3/10:ℝ)) := by
  obtain ⟨he,hf⟩ := total_real (measurable_U f)
  rw [norm_total,he,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_toReal (hf.mpr hi)]

theorem gaussian_norm : eLpNorm (rep gaussian) q volume = candidate := by
  rw [norm_mass gaussian_profile.integrable,gaussian_profile.mass_eq,candidate]

theorem best_lower : candidate ≤ best := by
  rw [← gaussian_norm]
  exact le_iSup (fun f : {f : H // ‖f‖ = 1} => eLpNorm (rep f) q volume)
    ⟨gaussian,gaussian_profile.unit⟩

end Strichartz.Free
