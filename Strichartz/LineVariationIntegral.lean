module

public import Strichartz.NormalizedHeightDerivative
import all Strichartz.NormalizedHeightDerivative
public import Strichartz.LineMixed
import all Strichartz.LineMixed

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The variation hypothesis now reduces to a single explicitly defined
integral estimate. Differentiability of the actual curve is proved. -/
noncomputable section
open Real
namespace Strichartz.Free.Decomposition
open Gauss LineScalar
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}
set_option maxHeartbeats 1000000

def GroundVariationBound (p : LineH) :=
  ∀ z:ℝ, 0<z → z≤1/4 →
    firstVariation (d.planeCurve p z) (lineSquare p) ≤
      (1-z)^(7/6:ℝ)*(moment (d.planeCurve p z))^(1/3:ℝ)*LineScalar.R (z/(1-z))

theorem curve_height_derivative (hp : d.BestLine a p) (hu : 0<d.miss p)
    {z : ℝ} (hz : 0<z) (hz' : z<1) :
    ∃ v:ℝ, HasDerivAt (fun s => height (d.planeCurve p s)) v z ∧
      z*v=5/3*(height (d.planeCurve p z)-
        firstVariation (d.planeCurve p z) (lineSquare p)/
          (√(1-z)*(moment (d.planeCurve p z))^(1/3:ℝ))) := by
  have hn : d.planeCurve p z≠0 := by
    intro h
    have he := d.curve_unit hp hu hz.le hz'.le
    rw [h,norm_zero] at he
    norm_num at he
  exact normalized_height_deriv (lineSquare p) (d.planeDirection p) hz hz' hn

theorem variation_of_ground_integral (hp : d.BestLine a p) (hu : 0<d.miss p)
    (hb : d.GroundVariationBound p) : d.VariationBound p := by
  intro z hz hz'
  have hzone : z<1 := by linarith
  obtain ⟨v,hd,hv⟩ := d.curve_height_derivative hp hu hz hzone
  refine ⟨v,hd,?_⟩
  have hbase : 0<1-z := sub_pos.mpr hzone
  have hn : d.planeCurve p z≠0 := by
    intro h
    have he := d.curve_unit hp hu hz.le hzone.le
    rw [h,norm_zero] at he
    norm_num at he
  have hM : 0<moment (d.planeCurve p z) := moment_pos hn
  have hden : 0<√(1-z)*(moment (d.planeCurve p z))^(1/3:ℝ) :=
    mul_pos (sqrt_pos.mpr hbase) (Real.rpow_pos_of_pos hM _)
  have he : (1-z)^(7/6:ℝ)=√(1-z)*(1-z)^(2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hbase]
    norm_num
  have hb' : firstVariation (d.planeCurve p z) (lineSquare p)/
      (√(1-z)*(moment (d.planeCurve p z))^(1/3:ℝ)) ≤
        (1-z)^(2/3:ℝ)*LineScalar.R (z/(1-z)) := by
    apply (div_le_iff₀ hden).mpr
    calc
      _ ≤ (1-z)^(7/6:ℝ)*(moment (d.planeCurve p z))^(1/3:ℝ)*LineScalar.R (z/(1-z)) := hb z hz hz'
      _ = _ := by rw [he]; ring
  linarith only [hv,hb']

end Strichartz.Free.Decomposition
