module

public import Strichartz.SixDensityBase
import all Strichartz.SixDensityBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Isometry for functions of the center and radial variable

The pushforward is allowed to have any measurable density positive
almost everywhere on the half line. No injectivity of J is assumed.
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

def unweight (ρ : ℝ → ℝ) (F : Full) (z : Plane₂ × ℝ) : ℂ :=
  (↑√(ρ z.2):ℂ)⁻¹ * F z

include hm in
private theorem unweight_measurable (F : Full) : Measurable (unweight ρ F) :=
  (hm.comp measurable_snd).sqrt.complex_ofReal.inv.mul (Lp.stronglyMeasurable F).measurable

include hp in
private theorem weight_cancel (F : Full) :
    (fun z : Plane₂ × ℝ => (↑√(ρ z.2):ℂ) * unweight ρ F z) =ᵐ[V.prod halfLine] ⇑F := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp] with z hz
  have hn : (↑√(ρ z.2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hz).ne'
  exact mul_inv_cancel_left₀ hn _

include hm hp hJ in
theorem unweight_mem (F : Full) : MemLp (unweight ρ F ∘ J) 2 p.μ :=
  (lift_mem_iff p hm hp hJ (unweight_measurable hm F)).mpr
    ((Lp.memLp F).ae_eq (weight_cancel hp F).symm)

private theorem l2_energy {α : Type} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

def pullback (F : Full) : p.Space := (unweight_mem p hm hp hJ F).toLp _

include hm hp hJ in
private theorem pullback_ae (F : Full) :
    ⇑(pullback p hm hp hJ F) =ᵐ[p.μ] unweight ρ F ∘ J :=
  (unweight_mem p hm hp hJ F).coeFn_toLp

include hm hp hJ in
theorem pullback_norm (F : Full) : ‖pullback p hm hp hJ F‖ = ‖F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_energy,l2_energy]
  calc
    _ = ∫ x, ‖unweight ρ F (J x)‖^2 ∂p.μ := by
      apply integral_congr_ae
      filter_upwards [pullback_ae p hm hp hJ F] with x hx
      rw [hx,Function.comp_apply]
    _ = _ := by
      rw [lift_integral p hm hp hJ (unweight_measurable hm F)]
      apply integral_congr_ae
      filter_upwards [weight_cancel hp F] with z hz
      rw [hz]

def lift : Full →ₗᵢ[ℂ] p.Space where
  toFun := pullback p hm hp hJ
  map_add' F G := by
    apply Lp.ext
    filter_upwards [pullback_ae p hm hp hJ (F+G),
      Lp.coeFn_add (pullback p hm hp hJ F) (pullback p hm hp hJ G),
      pullback_ae p hm hp hJ F,pullback_ae p hm hp hJ G,
      Measure.QuasiMeasurePreserving.ae (lift_quasi p hm hJ) (Lp.coeFn_add F G)] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.add_apply,h₃,h₄]
    simp only [Function.comp_apply,unweight,h₅,Pi.add_apply,mul_add]
  map_smul' c F := by
    apply Lp.ext
    filter_upwards [pullback_ae p hm hp hJ (c • F),
      Lp.coeFn_smul c (pullback p hm hp hJ F),pullback_ae p hm hp hJ F,
      Measure.QuasiMeasurePreserving.ae (lift_quasi p hm hJ) (Lp.coeFn_smul c F)] with x h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,Function.comp_apply,unweight,h₄,smul_eq_mul]
    ring
  norm_map' := pullback_norm p hm hp hJ

theorem lift_ae (F : Full) : ∀ᵐ x ∂p.μ,
    lift p hm hp hJ F x = (↑√(ρ (J x).2):ℂ)⁻¹ * F (J x) := by
  change ∀ᵐ x ∂p.μ, pullback p hm hp hJ F x = unweight ρ F (J x)
  exact pullback_ae p hm hp hJ F

theorem mem_range_lift {v : p.Space} {g : Plane₂ × ℝ → ℂ} (hg : Measurable g)
    (hv : ∀ᵐ x ∂p.μ, v x = g (J x)) : v ∈ Set.range (lift p hm hp hJ) := by
  have hu : MemLp (g ∘ J) 2 p.μ := (Lp.memLp v).ae_eq hv
  have hF := (lift_mem_iff p hm hp hJ hg).mp hu
  refine ⟨hF.toLp _,Lp.ext ?_⟩
  filter_upwards [lift_ae p hm hp hJ (hF.toLp _),hv,
    Measure.QuasiMeasurePreserving.ae (lift_quasi p hm hJ) hF.coeFn_toLp,
    Measure.QuasiMeasurePreserving.ae (lift_quasi p hm hJ)
      (Measure.quasiMeasurePreserving_snd.ae hp)] with x hx h₁ h₂ h₃
  have hn : (↑√(ρ (J x).2):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 h₃).ne'
  rw [hx,h₁,h₂,inv_mul_cancel_left₀ hn]

end Strichartz.Free.Stability.Six
