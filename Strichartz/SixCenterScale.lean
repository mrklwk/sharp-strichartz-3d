module

public import Strichartz.SixCenter
import all Strichartz.SixCenter

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Center scaling and cancellation for the tangent frame

In two dimensions both translations and frequencies are scaled by
`√k`. Orthogonal windows give orthogonal coefficient functions, even
with different signals in the two terms. -/
noncomputable section
open MeasureTheory Real Module
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Six
local instance : Measure.IsAddHaarMeasure (volume : Measure PhaseSpace) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem dilation {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℝ) (hk : 0 < k) (u : PhaseSpace → F) :
    (∫ p : PhaseSpace, u (√k • p)) = (k^2)⁻¹ • (∫ p, u p) := by
  have hd : finrank ℝ Plane₂ = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,finrank_prod,finrank_self]
  have ht : finrank ℝ PhaseSpace = 2*2 := by rw [finrank_prod,hd]
  rw [Measure.integral_comp_smul_of_nonneg volume u (√k) (hR := sqrt_nonneg k),
    ht,pow_mul,sq_sqrt hk.le]

theorem moyal_scaled (k : ℝ) (hk : 0 < k) (f w g v : PlaneH) :
    Integrable (fun p : PhaseSpace => ⟪center f w (√k • p),center g v (√k • p)⟫_ℂ) ∧
    (∫ p : PhaseSpace, ⟪center f w (√k • p),center g v (√k • p)⟫_ℂ) =
      (k^2)⁻¹ • (⟪f,g⟫_ℂ * ⟪v,w⟫_ℂ) := by
  refine ⟨(center_cross_integrable f w g v).comp_smul (sqrt_pos.mpr hk).ne',?_⟩
  rw [← moyal f w g v]
  exact dilation k hk (fun p => ⟪center f w p,center g v p⟫_ℂ)

theorem center_scaled (k : ℝ) (hk : 0 < k) (f : PlaneH) {w : PlaneH} (hw : ‖w‖ = 1) :
    Integrable (fun p : PhaseSpace => ‖center f w (√k • p)‖^2) ∧
    (∫ p : PhaseSpace, ‖center f w (√k • p)‖^2) = ‖f‖^2 / k^2 := by
  refine ⟨(center_integrable f w).comp_smul (sqrt_pos.mpr hk).ne',?_⟩
  rw [dilation k hk (fun p => ‖center f w p‖^2),center_norm,hw,smul_eq_mul]
  ring

theorem center_orthogonal (k : ℝ) (hk : 0 < k) (f g : PlaneH) {w v : PlaneH}
    (ho : ⟪w,v⟫_ℂ = 0) :
    (∫ p : PhaseSpace, ⟪center f w (√k • p),center g v (√k • p)⟫_ℂ) = 0 := by
  rw [(moyal_scaled k hk f w g v).2,inner_eq_zero_symm.mp ho,mul_zero]
  exact smul_zero _

/-- Cancellation of the two center terms in the radial tangent. -/
theorem center_pair (k : ℝ) (hk : 0 < k) (f g : PlaneH) {w v : PlaneH}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪w,v⟫_ℂ = 0) :
    Integrable (fun p : PhaseSpace => ‖center f w (√k • p) + center g v (√k • p)‖^2) ∧
    (∫ p : PhaseSpace, ‖center f w (√k • p) + center g v (√k • p)‖^2) =
      (‖f‖^2 + ‖g‖^2) / k^2 := by
  obtain ⟨ha,ea⟩ := center_scaled k hk f hw
  obtain ⟨hb,eb⟩ := center_scaled k hk g hv
  have hc := (moyal_scaled k hk f w g v).1
  have hd := hc.re.const_mul (2:ℝ)
  simp_rw [norm_add_sq (𝕜 := ℂ)]
  refine ⟨(ha.add hd).add hb,?_⟩
  erw [integral_add (ha.add hd) hb,integral_add ha hd,ea,eb,integral_const_mul,
    integral_re hc,center_orthogonal k hk f g ho,map_zero]
  ring

theorem center_radial (k : ℝ) (hk : 0 < k) (f g : PlaneH) {w v : PlaneH}
    (hw : ‖w‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪w,v⟫_ℂ = 0) :
    Integrable (fun p : PhaseSpace =>
      ‖(center f w (√k • p) + center g v (√k • p)) / (↑√k : ℂ)‖^2) ∧
    (∫ p : PhaseSpace, ‖(center f w (√k • p) + center g v (√k • p)) / (↑√k : ℂ)‖^2) =
      (‖f‖^2 + ‖g‖^2) / k^3 := by
  obtain ⟨hi,he⟩ := center_pair k hk f g hw hv ho
  simp only [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt hk.le]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div,he]
  ring

end Strichartz.Free.Six
