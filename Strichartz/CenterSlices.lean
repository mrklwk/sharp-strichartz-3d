module

public import Strichartz.CenterRows
import all Strichartz.CenterRows
public import Strichartz.LeaderArcSlice
import all Strichartz.LeaderArcSlice

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Center
open Lens

variable (cₐ : Coefficients) (hcₐ : cₐ.Valid)
include hcₐ

set_option maxHeartbeats 1600000 in
theorem line_bound_coeff {q : ℝ} (hq : 0 < q) {v r : ℝ → ℂ} (g : ℂ) (hv : MemLp (tilt v) 2 volume)
    (hr : MemLp r 2 volume)
    (hb : 0 < mean v) (hs : 0 ≤ variance v)
    (hm : (variance v + mean v^2)^2 ≤ mean v * third v)
    (hi : Integrable (fun y => ⟪g*tilt v y,r y⟫_ℝ))
    (hj : Integrable (fun y => ⟪g*v y,r y⟫_ℝ))
    (hz : (∫ y, ⟪g*v y,r y⟫_ℝ) = 0) :
    3*(cₐ.c₀*(∫ y, ‖g*v y‖^(10/3:ℝ)) + ∫ y, deriv (g*v y) (r y)) ≤
      C * (((2*cₐ.c₁)*q)*(4*‖g‖^2*‖g‖^2) + ((2*cₐ.c₂)*q)*(∫ y, 4*‖g‖^2*‖r y‖^2) +
      (cₐ.c₃/q^2)*third v*(∫ y, ‖r y‖^2) +
      ((cₐ.c₀/q^2)*cₐ.b^2*mean v^3*‖g‖^2 - (cₐ.c₃/q^2)*mean v^3*(∫ y, ‖r y‖^2)) +
      (3/q^2)*(cₐ.b*mean v)^2*(∫ y, ⟪g*tilt v y,r y⟫_ℝ)) := by
  have hd : (∫ y, deriv (g*v y) (r y)) = C*P g^2*(∫ y, ⟪g*tilt v y,r y⟫_ℝ) := by
    simp only [deriv_eq,integral_const_mul,integral_add hi (hj.const_mul (mean v)),hz,
      mul_zero,add_zero]
  have hc := hcₐ.centered (mul_nonneg hq.le (P_nn g)) hb hs hm (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
    (line_cauchy g hv hr)
  rw [mul_pow q, mul_pow q, P_cube] at hc
  rw [mass_eq,hd,integral_const_mul]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hc C_pos.le]

local notation "μ" => (Measure.prod (volume : Measure Plane) (volume : Measure ℝ))

set_option maxHeartbeats 1200000 in
theorem space_bound_coeff {q : ℝ} (hq : 0 < q) {g : Plane → ℂ} {v : ℝ → ℂ} {r u : Lens.Space → ℂ}
    (hr : Measurable r)
    (he : ∀ᵐ z ∂μ, u z = g z.1*v z.2)
    (hi : Integrable (fun z => ‖u z‖^(10/3:ℝ)) μ)
    (hj : Integrable (fun z => deriv (u z) (r z)) μ)
    (hg : Integrable (fun x => ‖g x‖^2)) (heg : (∫ x, ‖g x‖^2) = 1)
    (hi₄ : Integrable (fun x => 4*‖g x‖^2*‖g x‖^2))
    (hir : Integrable (fun z => ‖r z‖^2) μ) (her : (∫ z, ‖r z‖^2 ∂μ) = 1)
    (him : Integrable (fun z => 4*‖g z.1‖^2 * ‖r z‖^2) μ)
    (hv : MemLp (tilt v) 2 volume) (hb : 0 < mean v) (hs : 0 ≤ variance v)
    (hm : (variance v + mean v^2)^2 ≤ mean v*third v)
    (h₁ : Integrable (pr g v r) μ)
    (e₁ : ∀ᵐ x ∂volume, (∫ y, pr g v r (x,y)) = 0)
    (h₂ : Integrable (pr g (tilt v) r) μ)
    (e₂ : (∫ z, pr g (tilt v) r z ∂μ) = 0) :
    3*(cₐ.c₀*(∫ z, ‖u z‖^(10/3:ℝ) ∂μ) + ∫ z, deriv (u z) (r z) ∂μ) ≤
      C * (((2*cₐ.c₁)*q)*(∫ x, 4*‖g x‖^2*‖g x‖^2) +
        ((2*cₐ.c₂)*q)*(∫ z, 4*‖g z.1‖^2 * ‖r z‖^2 ∂μ) +
        (cₐ.c₃/q^2)*third v + (cₐ.c₄/q^2)*mean v^3) := by
  have hl := ((hi.integral_prod_left.const_mul (cₐ.c₀)).add hj.integral_prod_left).const_mul 3
  have ha := hi₄.const_mul (((2*cₐ.c₁)*q))
  have hc := him.integral_prod_left.const_mul (((2*cₐ.c₂)*q))
  have hd := hir.integral_prod_left.const_mul ((cₐ.c₃/q^2)*third v)
  have hf := hg.const_mul ((cₐ.c₀/q^2)*cₐ.b^2*mean v^3)
  have hk := hir.integral_prod_left.const_mul ((cₐ.c₃/q^2)*mean v^3)
  have ho := h₂.integral_prod_left.const_mul ((3/q^2)*(cₐ.b*mean v)^2)
  have hu := integral_mono_ae hl (((((ha.add hc).add hd).add (hf.sub hk)).add ho).const_mul C)
    (by
      filter_upwards [Measure.ae_ae_of_ae_prod he, hir.prod_right_ae,
        h₁.prod_right_ae,h₂.prod_right_ae,e₁] with x hx hx' hx₁ hx₂ ex
      have hxr : MemLp (fun y => r (x,y)) 2 volume :=
        (memLp_two_iff_integrable_sq_norm (hr.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr hx'
      have eqi : (∫ y, ‖u (x,y)‖^(10/3:ℝ)) = (∫ y, ‖g x*v y‖^(10/3:ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hx] with y hy
        rw [hy]
      have eqj : (∫ y, deriv (u (x,y)) (r (x,y))) =
          ∫ y, deriv (g x*v y) (r (x,y)) := by
        apply integral_congr_ae
        filter_upwards [hx] with y hy
        rw [hy]
      simp only [Pi.add_apply,Pi.sub_apply,eqi,eqj]
      exact line_bound_coeff cₐ hcₐ hq (g x) hv hxr hb hs hm hx₂ hx₁ ex)
  rw [integral_const_mul,integral_add' (hi.integral_prod_left.const_mul _) hj.integral_prod_left,
    integral_const_mul,← integral_prod _ hi,← integral_prod _ hj,integral_const_mul] at hu
  have h₃ := ha.add hc
  have h₄ := h₃.add hd
  have h₅ := h₄.add (hf.sub hk)
  rw [integral_add' h₅ ho, integral_add' h₄ (hf.sub hk), integral_add' h₃ hd,integral_add' ha hc,
    integral_sub' hf hk] at hu
  simp only [integral_const_mul,← integral_prod _ hir,← integral_prod _ h₂,
    heg,her,e₂,mul_zero,mul_one,add_zero] at hu
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ C_pos.le)
  rw [integral_prod _ him]
  simp only [integral_const_mul]
  have hm := mul_le_mul_of_nonneg_right hcₐ.last (pow_nonneg hb.le 3)
  field_simp
  nlinarith only [hm]

variable {F : H} {ι : Type} [Nonempty ι] (d : Decomposition F ι) (t : ℝ)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)
local notation "g₁" => (fun x => planeRep (d.g o₁) (t,x))
local notation "v₁" => (fun y => lineRep (d.v o₁) (t,y))
local notation "r₁" => (fun z => U d.R (t,z))
local notation "u₁" => (fun z => U d.G (t,z))

set_option maxHeartbeats 500000 in
theorem slice_bound_coeff {q : ℝ} (hq : 0 < q) (hi : Integrable (fun z => ‖u₁ z‖^(10/3:ℝ)) μ)
    (hj : Integrable (fun z => deriv (u₁ z) (r₁ z)) μ)
    (hi₄ : Integrable (fun x => 4*‖g₁ x‖^2*‖g₁ x‖^2))
    (him : Integrable (fun z => 4*‖g₁ z.1‖^2 * ‖r₁ z‖^2) μ)
    (hi₆ : Integrable (fun y => 2*√3*‖v₁ y‖^4*‖v₁ y‖^2)) :
    3*(cₐ.c₀*(∫ z, ‖u₁ z‖^(10/3:ℝ) ∂μ) + ∫ z, deriv (u₁ z) (r₁ z) ∂μ) ≤
      C * (((2*cₐ.c₁)*q)*(∫ x, 4*‖g₁ x‖^2*‖g₁ x‖^2) +
        ((2*cₐ.c₂)*q)*(∫ z, 4*‖g₁ z.1‖^2 * ‖r₁ z‖^2 ∂μ) +
        (cₐ.c₃/q^2)*third v₁ + (cₐ.c₄/q^2)*mean v₁^3) := by
  have hr : Measurable r₁ := (measurable_U d.R).comp (measurable_const.prodMk measurable_id)
  have hv : Measurable v₁ := (lineRep_measurable _).comp (measurable_const.prodMk measurable_id)
  obtain ⟨ig,eg⟩ := Extract.plane_unit (d.plane.norm_eq_one o₁) t
  obtain ⟨ir,er⟩ := iso_unit (freeIso_ae t d.R) (by rw [LinearIsometry.norm_map,R_norm d])
  obtain ⟨iv,ev⟩ := iso_unit (freeLineIso_ae t (d.v o₁)) (by rw [LinearIsometry.norm_map,d.line.norm_eq_one])
  obtain ⟨i₁,b₁,s₁,m₁⟩ := moments hv iv ev hi₆
  have ht := tilt_mem hv i₁
  obtain ⟨h₁,e₁⟩ := row_zero d t
  obtain ⟨h₂,e₂⟩ := pair_rep (freePlaneIso_ae t (d.g o₁)) ht.coeFn_toLp (freeIso_ae t d.R)
  exact space_bound_coeff cₐ hcₐ hq hr (flow_factor_rep t (d.g o₁) (d.v o₁)) hi hj ig eg hi₄ ir er him ht b₁ s₁ m₁
    h₁ e₁ h₂ (e₂.trans (orth d t _ _ (.inl rfl)))

end Strichartz.Free.Center
