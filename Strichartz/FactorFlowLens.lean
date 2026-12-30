module

public import Strichartz.FactorFlowDilation
import all Strichartz.FactorFlowDilation
public import Strichartz.FactorFlow
import all Strichartz.FactorFlow

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Separated initial states in the compactified spacetime integral -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Lens

theorem first_factor (g : PlaneH) (v : LineH) {θ : ℝ} (hθ : θ ∈ window) :
    ∀ᵐ x ∂(volume : Measure Lens.Space),
      Lens.first (U (separatedInput g v)) θ x = planeFirst g θ x.1 * lineFirst v θ x.2 := by
  letI := Lens.haar
  have hc := cos_pos_of_mem_Ioo hθ
  have ha : ((cos θ)^(3/2:ℝ))⁻¹ = (cos θ)⁻¹*((cos θ)^(1/2:ℝ))⁻¹ := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hc,Real.rpow_one,mul_inv]
  filter_upwards [(Measure.quasiMeasurePreserving_smul volume (inv_pos.mpr hc).ne').ae
    (flow_factor_rep (time θ) g v)] with x hx
  have he : Complex.exp (↑((3*θ-radiusSq x*tan θ)/2:ℝ) * Complex.I) =
      Complex.exp (↑((2*θ-(x.1.1^2+x.1.2^2)*tan θ)/2:ℝ)*Complex.I) *
      Complex.exp (↑((θ-x.2^2*tan θ)/2:ℝ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    unfold radiusSq
    push_cast
    ring
  rw [Lens.first,planeFirst,lineFirst,he,ha,hx,Complex.ofReal_mul]
  simp only [Prod.smul_fst,Prod.smul_snd]
  ring

theorem compactify_factor_slice (g : PlaneH) (v : LineH) :
    ∀ᵐ θ ∂angle, ∀ᵐ x ∂(volume : Measure Lens.Space),
      compactify U (separatedInput g v) (θ,x) = planeOsc g θ x.1 * lineOsc v θ x.2 := by
  letI := Lens.haar
  filter_upwards [angle_windows] with θ h
  by_cases hθ : θ ∈ window
  · simpa only [compactify,Lens.inverse,planeOsc,lineOsc,if_pos hθ] using first_factor g v hθ
  · have he := (Measure.quasiMeasurePreserving_smul volume
      (show (-1:ℝ) ≠ 0 by norm_num)).ae (first_factor g v (h.resolve_left hθ))
    simpa only [compactify,Lens.inverse,planeOsc,lineOsc,if_neg hθ,neg_one_smul,
      Prod.fst_neg,Prod.snd_neg] using he

theorem compactify_factor (g : PlaneH) (v : LineH) :
    compactify U (separatedInput g v) =ᵐ[normalized]
      fun z => planeOsc g z.1 z.2.1 * lineOsc v z.1 z.2.2 := by
  have hm := inverse_measurable (measurable_U (separatedInput g v))
  have hn : Measurable (fun z : ℝ × Lens.Space => planeOsc g z.1 z.2.1 * lineOsc v z.1 z.2.2) :=
    ((planeOsc_measurable g).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((lineOsc_measurable v).comp (measurable_fst.prodMk measurable_snd.snd))
  apply Measure.ae_smul_measure
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm hn)).2
  exact compactify_factor_slice g v

end Strichartz.Free
