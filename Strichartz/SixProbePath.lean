module

public import Strichartz.SixProbeNorm
import all Strichartz.SixProbeNorm
public import Strichartz.SixProbeHol
import all Strichartz.SixProbeHol

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Tangent and weak holomorphy of the disk -/
noncomputable section
open MeasureTheory Real Metric Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Stability.SixProbe
open Gauss

def first (p : PlaneH) (r : ℝ) (y : Plane₂) := slope p y (line r 1 0) 0
def second (p : PlaneH) (r : ℝ) (y : Plane₂) := slope p y (line r 0 1) 0
def radial (p : PlaneH) (r : ℝ) (y : Plane₂) := p - slope p y 0 ↑r

variable {p : PlaneH} {r : ℝ} {y : Plane₂}

theorem first_ae (h : centered p r y) (hr : 0 < r) :
    ∀ᵐ x ∂volume, first p r y x = p x * (↑(√(2*r)) * ↑(x-y).ofLp.1) := by
  filter_upwards [slope_ae h hr (line r 1 0) 0] with x hx
  simp only [first,hx,line_apply,one_mul,zero_mul,add_zero,zero_add]

theorem second_ae (h : centered p r y) (hr : 0 < r) :
    ∀ᵐ x ∂volume, second p r y x = p x * (↑(√(2*r)) * ↑(x-y).ofLp.2) := by
  filter_upwards [slope_ae h hr (line r 0 1) 0] with x hx
  simp only [second,hx,line_apply,one_mul,zero_mul,zero_add]

theorem radial_ae (h : centered p r y) (hr : 0 < r) :
    ∀ᵐ x ∂volume, radial p r y x = p x * (1-↑r*(↑‖x-y‖:ℂ)^2) := by
  filter_upwards [slope_ae h hr 0 ↑r,Lp.coeFn_sub p (slope p y 0 ↑r)] with x hx he
  rw [radial,he,Pi.sub_apply,hx,_root_.zero_apply]
  ring

namespace Direction
variable (d : Direction)

@[simp] theorem zero_Q : d.Q 0 = 0 := by simp [Q,quad]
@[simp] theorem zero_A (r : ℝ) : d.A r 0 = 0 := by simp [A]
@[simp] theorem zero_B : d.B 0 = 0 := by simp [B]
@[simp] theorem zero_C : d.C 0 = 1 := by simp [C]

theorem zero_K (p : PlaneH) (r : ℝ) (y : Plane₂) : d.K p r y 0 = p := by
  simp [K,probe_zero]

private theorem derivative_Q : HasDerivAt d.Q d.β 0 := by
  change HasDerivAt (fun z : ℂ => z*d.β-z^2*d.c/2) d.β 0
  have ht := hasDerivAt_id' (0:ℂ)
  simpa [Q,quad,Pi.pow_def] using
    ((ht.mul_const d.β).fun_sub (((ht.pow 2).mul_const d.c).div_const 2))

private theorem derivative_A (r : ℝ) : deriv (d.A r) 0 = ↑r*d.β := by
  have hd := d.derivative_Q
  have hn : 1+d.Q 0 ≠ 0 := by simp
  have h : HasDerivAt (d.A r) (↑r*d.β) 0 := by
    change HasDerivAt (fun z : ℂ => (r:ℂ)*(d.Q z/(1+d.Q z))) (↑r*d.β) 0
    simpa [A] using ((hd.fun_div (hd.const_add 1) hn).const_mul (↑r:ℂ))
  exact h.deriv

private theorem derivative_B : deriv d.B 0 = 1 := by
  have hn : 1+d.Q 0 ≠ 0 := by simp
  have h : HasDerivAt d.B 1 0 := by
    change HasDerivAt (fun z : ℂ => z/(1+d.Q z)) 1 0
    simpa [B] using (hasDerivAt_id' (0:ℂ)).fun_div (d.derivative_Q.const_add 1) hn
  exact h.deriv

private theorem derivative_C : HasDerivAt d.C (-d.β) 0 := by
  change HasDerivAt (fun z : ℂ => Complex.exp (-(z^2*d.c/(1+d.Q z))/2)/(1+d.Q z)) (-d.β) 0
  have hn : 1+d.Q 0 ≠ 0 := by simp
  have hq := d.derivative_Q.const_add 1
  have h₂ := ((hasDerivAt_id' (0:ℂ)).pow 2).mul_const d.c
  simpa [C,Pi.pow_def,Pi.neg_def] using
    ((((h₂.fun_div hq hn).neg.div_const 2).cexp).fun_div hq hn)

private theorem diff_A (r : ℝ) : DifferentiableOn ℂ (d.A r) (ball 0 1) := by
  intro z hz
  have hn := d.denom (z := z) (by simpa using hz)
  apply DifferentiableAt.differentiableWithinAt
  have hq : DifferentiableAt ℂ d.Q z := by unfold Q quad; fun_prop
  unfold A
  fun_prop (disch := exact hn)

private theorem diff_B : DifferentiableOn ℂ d.B (ball 0 1) := by
  intro z hz
  have hn := d.denom (z := z) (by simpa using hz)
  apply DifferentiableAt.differentiableWithinAt
  have hq : DifferentiableAt ℂ d.Q z := by unfold Q quad; fun_prop
  unfold B
  fun_prop (disch := exact hn)

private theorem diff_C : DifferentiableOn ℂ d.C (ball 0 1) := by
  intro z hz
  have hn := d.denom (z := z) (by simpa using hz)
  apply DifferentiableAt.differentiableWithinAt
  have hq : DifferentiableAt ℂ d.Q z := by unfold Q quad; fun_prop
  unfold C
  fun_prop (disch := first | exact hn | norm_num)

theorem holomorphic (g : PlaneH) (h : centered p r y) (hr : 0 < r) :
    DifferentiableOn ℂ (fun z => ⟪g,d.K p r y z⟫_ℂ) (ball 0 1) := by
  simp only [K,inner_smul_right]
  refine d.diff_C.mul ?_
  intro z hz
  exact (probe_deriv g _ h hr isOpen_ball hz (d.diff_A r) d.diff_B
    (fun _ hw => d.decay_pos hr (by simpa using hw))).2.differentiableAt.differentiableWithinAt

theorem derivative (g : PlaneH) (h : centered p r y) (hr : 0 < r) :
    deriv (fun z => ⟪g,d.K p r y z⟫_ℂ) 0 =
      d.u * ⟪g,first p r y⟫_ℂ + d.v * ⟪g,second p r y⟫_ℂ - d.β * ⟪g,radial p r y⟫_ℂ := by
  let L := line r d.u d.v
  have hd := (probe_deriv g L h hr isOpen_ball (mem_ball_self (by norm_num : (0:ℝ)<1))
    (d.diff_A r) d.diff_B (fun _ hw => d.decay_pos hr (by simpa using hw))).2
  simp only [K,inner_smul_right]
  rw [(d.derivative_C.fun_mul hd).deriv,d.zero_C,one_mul,d.zero_A,d.zero_B,
    probe_zero,d.derivative_A,d.derivative_B]
  have he : (∫ x, F g p y L 0 0 x * (↑r*d.β*(↑‖x-y‖:ℂ)^2+1*L (x-y))) =
      ⟪g,slope p y L (↑r*d.β)⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [slope_ae h hr L (↑r*d.β)] with x hx
    simp only [F,hx,RCLike.inner_apply,zero_mul,zero_add,Complex.exp_zero,one_mul]
    ring
  have hs : slope p y L (↑r*d.β) = d.u • first p r y + d.v • second p r y +
      d.β • (p-radial p r y) := by
    apply Lp.ext
    filter_upwards [slope_ae h hr L (↑r*d.β),first_ae h hr,second_ae h hr,radial_ae h hr,
      Lp.coeFn_add (d.u • first p r y + d.v • second p r y) (d.β • (p-radial p r y)),
      Lp.coeFn_add (d.u • first p r y) (d.v • second p r y),
      Lp.coeFn_smul d.u (first p r y),Lp.coeFn_smul d.v (second p r y),
      Lp.coeFn_smul d.β (p-radial p r y),Lp.coeFn_sub p (radial p r y)]
      with x hx h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    simp only [h₄,Pi.add_apply,h₅,h₆,h₇,h₈,Pi.smul_apply,smul_eq_mul,h₉,Pi.sub_apply,hx,h₁,h₂,h₃]
    unfold L
    rw [line_apply]
    ring
  rw [he,hs]
  simp only [inner_add_right,inner_sub_right,inner_smul_right]
  ring

end Direction
end Strichartz.Free.Stability.SixProbe
