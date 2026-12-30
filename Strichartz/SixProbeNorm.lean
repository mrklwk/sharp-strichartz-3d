module

public import Strichartz.SixProbeGauss
import all Strichartz.SixProbeGauss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Square norm of a Gaussian disk through any centered packet -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.SixProbe
open Gauss

structure Direction where
  u : ℂ
  v : ℂ
  β : ℂ
  unit : ‖u‖^2 + ‖v‖^2 + ‖β‖^2 = 1

namespace Direction
variable (d : Direction)
def c := d.u^2+d.v^2
def Q := quad d.β d.c
def A (r : ℝ) (z : ℂ) := (↑r:ℂ) * (d.Q z / (1+d.Q z))
def B (z : ℂ) := z / (1+d.Q z)
def C (z : ℂ) := Complex.exp (-(z^2*d.c/(1+d.Q z))/2) / (1+d.Q z)
def K (p : PlaneH) (r : ℝ) (y : Plane₂) (z : ℂ) :=
  d.C z • probe p y (line r d.u d.v) (d.A r z) (d.B z)

theorem bound : ‖d.c‖ ≤ 1-‖d.β‖^2 := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow,norm_pow]
  linarith only [d.unit]

theorem lt {z : ℂ} (hz : ‖z‖ < 1) : ‖d.Q z‖ < 1 :=
  (quad_bound d.bound hz).trans_lt hz

theorem denom {z : ℂ} (hz : ‖z‖ < 1) : 1+d.Q z ≠ 0 := by
  intro h
  have hq : d.Q z = -1 := by linear_combination h
  have h' := d.lt hz
  simp [hq] at h'

def ρ (q : ℂ) := 1-2*(q/(1+q)).re

private theorem rho_identity (q : ℂ) (h : 1+q ≠ 0) :
    ρ q = (1-‖q‖^2)/‖1+q‖^2 := by
  have hn := Complex.normSq_pos.mpr h
  rw [ρ,Complex.div_re,Complex.sq_norm,Complex.sq_norm]
  field_simp
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  ring

private theorem rho_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ρ (d.Q z) := by
  rw [rho_identity _ (d.denom hz)]
  exact div_pos (by nlinarith [d.lt hz,norm_nonneg (d.Q z)]) (sq_pos_of_pos
    (norm_pos_iff.mpr (d.denom hz)))

theorem decay (r : ℝ) (z : ℂ) : r - 2*(d.A r z).re = r * ρ (d.Q z) := by
  rw [A,Complex.re_ofReal_mul,ρ]
  ring

theorem decay_pos {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ < 1) : 0 < r - 2*(d.A r z).re := by
  rw [d.decay]
  exact mul_pos hr (d.rho_pos hz)

set_option maxHeartbeats 900000 in
private theorem complete (q w : ℂ) (h : 1+q ≠ 0) (hq : ‖q‖ < 1) :
    2*((w/(1+q)).re)^2 / ρ q - (w^2/(1+q)).re =
    (‖w‖^2 + (conj q * w^2).re)/(1-‖q‖^2) := by
  have hn := Complex.normSq_pos.mpr h
  have hq' : 0 < 1-Complex.normSq q := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg q]
  rw [rho_identity _ h,Complex.sq_norm,Complex.sq_norm,Complex.sq_norm,
    Complex.div_re,Complex.div_re]
  field_simp
  simp only [Complex.normSq_apply,sq,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im,Complex.conj_re,Complex.conj_im,Complex.mul_re,Complex.mul_im]
  ring

private theorem exponent_eq {z : ℂ} (hz : ‖z‖ < 1) :
    2*((d.B z*d.u).re^2+(d.B z*d.v).re^2)/ρ (d.Q z) -
      (z^2*d.c/(1+d.Q z)).re = exponent d.β d.c z := by
  have he : z^2*d.c = (z*d.u)^2 + (z*d.v)^2 := by unfold c; ring
  rw [B,div_mul_eq_mul_div,div_mul_eq_mul_div,he,add_div,Complex.add_re,
    mul_add,add_div,add_sub_add_comm,complete _ _ (d.denom hz) (d.lt hz),
    complete _ _ (d.denom hz) (d.lt hz),← add_div]
  unfold exponent
  rw [he,mul_add,Complex.add_re,norm_mul,norm_mul,mul_pow,mul_pow]
  rw [show 1-‖d.β‖^2 = ‖d.u‖^2+‖d.v‖^2 by linarith only [d.unit]]
  unfold Q
  ring

private def w (r : ℝ) (z : ℂ) : Plane₂ :=
  WithLp.toLp 2 (√(2*r)*(d.B z*d.u).re,√(2*r)*(d.B z*d.v).re)

private theorem w_eq (r : ℝ) (z : ℂ) (t : Plane₂) :
    (d.B z * line r d.u d.v t).re = ⟪d.w r z,t⟫_ℝ := by
  simp only [w,WithLp.prod_inner_apply,(show ∀ x y : ℝ, ⟪x,y⟫_ℝ = y*x by intros; rfl),line_apply,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

private theorem w_sq {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖d.w r z‖^2 = 2*r*((d.B z*d.u).re^2+(d.B z*d.v).re^2) := by
  rw [w,WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt hr.le,mul_add]

theorem norm {p : PlaneH} {r : ℝ} {y : Plane₂} (h : centered p r y) (hr : 0 < r)
    {z : ℂ} (hz : ‖z‖ < 1) :
    ‖d.K p r y z‖^2 = Real.exp (exponent d.β d.c z)/(1-‖d.Q z‖^2) := by
  have hA := d.decay_pos hr hz
  have hK := probe_ae (mem_tilt h hr hA (d.B z) (line r d.u d.v))
  rw [K,norm_smul,mul_pow,norm_integral,
    integral_congr_ae (hK.mono fun _ he => congrArg (fun t : ℂ => ‖t‖^2) he),
    tilt_integral h hA _ (d.w_eq r z),d.w_sq hr,d.decay,C,norm_div,div_pow,Complex.norm_exp,
    sq (Real.exp _),← Real.exp_add,Complex.div_ofNat_re,Complex.neg_re]
  have hρ := d.rho_pos hz
  have hD := d.denom hz
  have ht := d.exponent_eq hz
  rw [show 2*r*((d.B z*d.u).re^2+(d.B z*d.v).re^2)/(r*ρ (d.Q z)) =
    2*((d.B z*d.u).re^2+(d.B z*d.v).re^2)/ρ (d.Q z) by field_simp,
    ← ht,Real.exp_sub,show ∀ x : ℝ, -x / 2 + -x / 2 = -x by intro x; ring,Real.exp_neg,rho_identity _ hD]
  have ht0 : 0 < 1-‖d.Q z‖^2 := by nlinarith [d.lt hz,norm_nonneg (d.Q z)]
  have ht1 := norm_pos_iff.mpr hD
  field_simp

end Direction
end Strichartz.Free.Stability.SixProbe
