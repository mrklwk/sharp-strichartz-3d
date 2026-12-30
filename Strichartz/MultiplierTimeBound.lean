module

public import Strichartz.EvenMultiplierTimeBound
import all Strichartz.EvenMultiplierTimeBound
public import Strichartz.OddMultiplierTimeBound
import all Strichartz.OddMultiplierTimeBound
public import Strichartz.HermiteSelection
import all Strichartz.HermiteSelection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complete parity multiplier has the required time-integrated
bounds on arbitrary L² inputs. The two parity pieces are orthogonal
selections in the actual shifted Hermite basis. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock Free.Gauss.Line.Fock.Basis GaussianMoments

variable {a : ℂ} (ha : 0 < a.re) (c : ℂ)

def evenModes : Set ℕ := {n | Even n}

def multiplierEnergy (f : LineH) (t : ℝ) : ℝ :=
  Free.Gauss.OscTime.μ a t *
    (∫ x : ℝ, evenMultiplier (coordinate (nu a t*(x-center a c t)))*
      ‖lineFlow t (hermiteSelect ha c evenModes f) x‖^2) +
  Free.Gauss.OscTime.μ a t *
    (∫ x : ℝ, oddMultiplier (coordinate (nu a t*(x-center a c t)))*
      ‖lineFlow t (hermiteSelect ha c evenModesᶜ f) x‖^2)

theorem multiplier_energy_integrable (f : LineH) : Integrable (multiplierEnergy ha c f) :=
  (even_time_integrable ha c _).add (odd_time_integrable ha c _)

theorem multiplier_time_required (f : LineH) (hf : ⟪unitPacket ha c,f⟫_ℂ = 0) :
    (∫ t : ℝ, multiplierEnergy ha c f t) ≤ (271/1000:ℝ)*‖f‖^2 := by
  have hz : (shifted ha c).repr f 0 = 0 := by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using hf
  have he := even_time_required ha c (hermiteSelect ha c evenModes f)
    (fun n hn => hermite_select_outside ha c evenModes f n hn) (by
      simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using
        hermite_select_zero ha c evenModes f 0 hz)
  have ho := odd_time_required ha c (hermiteSelect ha c evenModesᶜ f) (by
    simpa only [HilbertBasis.repr_apply_apply,shifted_zero] using
      hermite_select_zero ha c evenModesᶜ f 0 hz)
  simp only [multiplierEnergy]
  rw [integral_add (even_time_integrable ha c _)
    (odd_time_integrable ha c _)]
  have hn := hermite_select_norms ha c evenModes f
  linarith only [he,ho,hn]

theorem multiplier_time_high_required (f : LineH)
    (hf : ∀ n, n < 3 → (shifted ha c).repr f n = 0) :
    (∫ t : ℝ, multiplierEnergy ha c f t) ≤ (201/1000:ℝ)*‖f‖^2 := by
  have he := even_time_high_required ha c (hermiteSelect ha c evenModes f)
    (fun n hn => hermite_select_outside ha c evenModes f n hn)
    (fun n hn => hermite_select_zero ha c evenModes f n (hf n hn))
  have ho := odd_time_high_required ha c (hermiteSelect ha c evenModesᶜ f)
    (fun n hn => hermite_select_zero ha c evenModesᶜ f n (hf n hn))
  simp only [multiplierEnergy]
  rw [integral_add (even_time_integrable ha c _)
    (odd_time_integrable ha c _)]
  have hn := hermite_select_norms ha c evenModes f
  linarith only [he,ho,hn]

end Strichartz.Schmidt.Replace
