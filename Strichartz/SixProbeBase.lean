module

public import Strichartz.StabilityCurve
import all Strichartz.StabilityCurve

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Centered plane Gaussian measures

The Gaussian may have an arbitrary quadratic and linear phase. Only the
real width and the spatial center enter the norm of the probe. -/
noncomputable section
open MeasureTheory Real Metric Filter
open scoped Classical InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.SixProbe
open Gauss

def centered (p : PlaneH) (r : ℝ) (y : Plane₂) :=
  ∀ᵐ x ∂volume, ‖p x‖^2 = r/π * Real.exp (-r*‖x-y‖^2)

theorem norm_integral (p : PlaneH) : ‖p‖^2 = ∫ x, ‖p x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

theorem gauss_int {b : ℝ} (hb : 0 < b) (y : Plane₂) :
    (∫ x, Real.exp (-b*‖x-y‖^2)) = π/b := by
  rw [integral_sub_right_eq_self (fun t : Plane₂ => Real.exp (-b*‖t‖^2)) y,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  have he := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq
  rw [Module.finrank_prod] at he
  norm_num [Plane₂,he]

theorem exists_center {p : PlaneH} {a : ℂ} (hp : Width a p) :
    ∃ y, centered p a.re y := by
  obtain ⟨h₁,ha,C,L,_,h⟩ := hp
  let v := (InnerProductSpace.toDual ℝ Plane₂).symm (Complex.reCLM.comp L)
  let y := a.re⁻¹ • v
  have hv (x) : (L x).re = ⟪v,x⟫_ℝ := by symm; exact InnerProductSpace.toDual_symm_apply
  let k := ‖C‖^2 * Real.exp (a.re * ‖y‖^2)
  have he : ∀ᵐ x ∂volume, ‖p x‖^2 = k * Real.exp (-a.re*‖x-y‖^2) := by
    filter_upwards [h] with x hx
    rw [hx,norm_mul,mul_pow,Complex.norm_exp,sq (Real.exp _),← Real.exp_add,
      norm_sub_sq_real,real_inner_comm y x,show ⟪y,x⟫_ℝ = a.re⁻¹ * ⟪v,x⟫_ℝ from
        real_inner_smul_left _ _ _]
    unfold k
    rw [mul_assoc,← Real.exp_add]
    congr 2
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.div_ofNat_re,Complex.mul_re,Complex.neg_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,hv]
    field_simp
    ring
  have hm := (norm_integral p).trans (integral_congr_ae he)
  rw [h₁,one_pow,integral_const_mul,gauss_int ha] at hm
  have hk : k = a.re/π := by field_simp at hm ⊢; linarith only [hm]
  rw [hk] at he
  exact ⟨y,he⟩

def X : Plane₂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (WithLp.fstL 2 ℝ ℝ ℝ)
def Y : Plane₂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (WithLp.sndL 2 ℝ ℝ ℝ)

def line (r : ℝ) (u v : ℂ) : Plane₂ →L[ℝ] ℂ :=
  (↑(√(2*r)):ℂ) • (u • X + v • Y)

theorem line_apply (r : ℝ) (u v : ℂ) (x : Plane₂) :
    line r u v x = ↑(√(2*r)) * (u * ↑x.ofLp.1 + v * ↑x.ofLp.2) := rfl

def tilt (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (A B : ℂ) (x : Plane₂) : ℂ :=
  p x * Complex.exp (A * (↑‖x-y‖ : ℂ)^2 + B * L (x-y))

def probe (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (A B : ℂ) : PlaneH :=
  if h : MemLp (tilt p y L A B) 2 volume then h.toLp _ else 0

theorem probe_ae {p : PlaneH} {y : Plane₂} {L : Plane₂ →L[ℝ] ℂ} {A B : ℂ}
    (h : MemLp (tilt p y L A B) 2 volume) :
    ∀ᵐ x ∂volume, probe p y L A B x = tilt p y L A B x := by
  rw [probe,dif_pos h]
  exact h.coeFn_toLp

theorem measurable_tilt (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) (A B : ℂ) :
    AEStronglyMeasurable (tilt p y L A B) volume := by
  exact (Lp.aestronglyMeasurable p).mul (Continuous.aestronglyMeasurable (by fun_prop))

theorem probe_zero (p : PlaneH) (y : Plane₂) (L : Plane₂ →L[ℝ] ℂ) : probe p y L 0 0 = p := by
  have h : tilt p y L 0 0 = ⇑p := by ext x; simp [tilt]
  apply Lp.ext
  rw [← h]
  exact probe_ae (h.symm ▸ Lp.memLp p)

end Strichartz.Free.Stability.SixProbe
