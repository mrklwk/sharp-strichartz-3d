module

public import Strichartz.SharpGaussSpectrumOrthogonal
import all Strichartz.SharpGaussSpectrumOrthogonal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import all Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The gamma distribution of shape 3/2 and scale 1 -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free.Gauss.Spectrum

def gammaLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun x : ℝ =>
    ENNReal.ofReal ((Gamma (3/2))⁻¹ * (exp (-x) * x^(1/2:ℝ)))

private theorem gamma_rise (k : ℕ) :
    Gamma (3/2 + k) = Gamma (3/2) * rise (3/2) k := by
  induction k with
  | zero => simp [rise]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one (by positivity),ih,rise]
    ring

theorem gamma_moments : GammaMoments gammaLaw := by
  intro k
  have hg := Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)
  have he : (∫ x, x^k ∂gammaLaw) = rise (3/2) k := by
    rw [gammaLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc
      _ = (Gamma (3/2))⁻¹ * (∫ x in Ioi (0:ℝ), exp (-x) * x^((3/2:ℝ)+k-1)) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : 0 < x := hx
        rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
          show (3/2:ℝ)+k-1 = 1/2+k by ring,Real.rpow_add_natCast hx'.ne']
        ring
      _ = _ := by rw [← Gamma_eq_integral (by positivity),gamma_rise,inv_mul_cancel_left₀ hg.ne']
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (rise_pos (by norm_num) _).ne'),he⟩

end Strichartz.Free.Gauss.Spectrum
