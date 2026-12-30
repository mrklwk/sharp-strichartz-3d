module

public import Strichartz.ProjectFactor
import all Strichartz.ProjectFactor
public import Strichartz.SharpGaussTangentDeriv
import all Strichartz.SharpGaussTangentDeriv

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The line Bargmann transform at a complex width.
The linear term in the exponential ranges over the whole complex plane. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock
open Projection Projection.Model

def scale (a : ℂ) := √(2*a.re)
def mass (a : ℂ) := √(π/a.re)
def kernel (a z : ℂ) (t : ℝ) :=
  Complex.exp (-a*(t:ℂ)^2/2 + z * ↑(scale a*t))
def probe (a : ℂ) (v : LineH) (z : ℂ) (t : ℝ) := conj (v t) * kernel a z t
def integralAt (a : ℂ) (v : LineH) (z : ℂ) := ∫ t, probe a v z t
def transform (a : ℂ) (v : LineH) (z : ℂ) :=
  integralAt a v z * Complex.exp (-z^2/2) / (↑√(mass a*b):ℂ)

variable {a : ℂ} (ha : 0 < a.re)

include ha in
theorem scale_pos : 0 < scale a := by unfold scale; positivity

include ha in
theorem mass_pos : 0 < mass a := by unfold mass; positivity

include ha in
theorem scale_sq : scale a ^ 2 = 2*a.re := sq_sqrt (by positivity)

theorem kernel_sq (a z : ℂ) (t : ℝ) :
    ‖kernel a z t‖^2 = exp (-a.re*t^2 + 2*z.re*scale a*t) := by
  rw [kernel,Complex.norm_exp,← exp_natCast_mul]
  congr 1
  simp only [Complex.add_re,Complex.div_ofNat_re,← Complex.ofReal_pow,Complex.mul_re,
    Complex.neg_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Nat.cast_ofNat]
  ring

include ha in
theorem kernel_shift (z : ℂ) (t : ℝ) :
    ‖kernel a z t‖^2 = exp (2*z.re^2) * exp (-a.re*(t-z.re*scale a/a.re)^2) := by
  rw [kernel_sq,← exp_add]
  congr 1
  field_simp
  linear_combination z.re^2 * scale_sq ha

include ha in
theorem kernel_integral (z : ℂ) :
    (∫ t, ‖kernel a z t‖^2) = exp (2*z.re^2) * mass a := by
  simp_rw [kernel_shift ha z]
  rw [integral_const_mul,integral_sub_right_eq_self (fun t => exp (-a.re*t^2)),
    integral_gaussian,mass]

include ha in
theorem kernel_mem (z : ℂ) : MemLp (kernel a z) 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm (show Continuous (kernel a z) by
    unfold kernel; fun_prop).aestronglyMeasurable).mpr ?_
  by_contra h
  exact (mul_pos (exp_pos _) (mass_pos ha)).ne
    ((integral_undef h).symm.trans (kernel_integral ha z))

def packet (ha : 0 < a.re) (z : ℂ) : LineH := (kernel_mem ha z).toLp _

theorem packet_ae (z : ℂ) : ⇑(packet ha z) =ᵐ[volume] kernel a z := (kernel_mem ha z).coeFn_toLp

theorem norm_sq (v : LineH) : ‖v‖^2 = ∫ t, ‖v t‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem packet_sq (z : ℂ) : ‖packet ha z‖^2 = exp (2*z.re^2) * mass a := by
  rw [norm_sq,← kernel_integral ha z]
  apply integral_congr_ae
  filter_upwards [packet_ae ha z] with t ht
  rw [ht]

theorem packet_ne (z : ℂ) : ‖packet ha z‖ ≠ 0 := by
  intro he
  have h := packet_sq ha z
  rw [he,zero_pow (by decide : 2 ≠ 0)] at h
  exact (mul_pos (exp_pos _) (mass_pos ha)).ne h

theorem packet_probe (v : LineH) (z : ℂ) :
    (fun t => ⟪v t,packet ha z t⟫_ℂ) =ᵐ[volume] probe a v z := by
  filter_upwards [packet_ae ha z] with t ht
  rw [RCLike.inner_apply',ht]
  rfl

include ha in
theorem probe_integrable (v : LineH) (z : ℂ) : Integrable (probe a v z) :=
  (L2.integrable_inner (𝕜 := ℂ) v (packet ha z)).congr (packet_probe ha v z)

theorem integral_inner (v : LineH) (z : ℂ) : integralAt a v z = ⟪v,packet ha z⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (packet_probe ha v z).symm

end Strichartz.Free.Gauss.Line.Fock
