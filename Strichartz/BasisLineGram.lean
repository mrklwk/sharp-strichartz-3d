module

public import Strichartz.LineFockMass
import all Strichartz.LineFockMass
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import all Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The generating family of line Hermites at arbitrary complex width.
The two-packet Gaussian integral gives the exponential kernel. The resolution
of the identity implies that the generating family separates vectors. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace ComplexConjugate Topology
namespace Strichartz.Free.Gauss.Line.Fock.Basis
open Projection Projection.Model

variable {a : ℂ} (ha : 0 < a.re)

def gen (ha : 0 < a.re) (z : ℂ) : LineH :=
  (Complex.exp (-z^2/2) / (↑‖packet ha 0‖ : ℂ)) • packet ha z

theorem gen_zero : gen ha 0 = unitPacket ha 0 := by
  simp [gen,unitPacket]

private theorem packet_inner (z w : ℂ) :
    ⟪packet ha z,packet ha w⟫_ℂ =
      ((π:ℂ) / a.re) ^ (1 / 2 : ℂ) * Complex.exp ((conj z + w)^2/2) := by
  have hneg : (-(a.re:ℂ)).re < 0 := by simpa using ha
  have he := integral_cexp_quadratic hneg ((conj z + w) * ↑(scale a)) 0
  have hscale : (scale a:ℂ)^2 = 2 * ↑a.re := by exact_mod_cast scale_sq ha
  have hn : (a.re:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : 0 - ((conj z + w) * ↑(scale a))^2 / (4 * -(a.re:ℂ)) =
      (conj z + w)^2/2 := by
    rw [mul_pow,hscale]
    field_simp
    ring
  rw [hc,neg_neg] at he
  rw [← he,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [packet_ae ha z,packet_ae ha w] with t hz hw
  rw [hz,hw,RCLike.inner_apply',kernel,kernel,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  have ha' := Complex.add_conj a
  simp only [Complex.ofReal_mul,Complex.ofReal_ofNat] at ha'
  simp only [map_add,map_mul,map_div₀,map_neg,map_pow,Complex.conj_ofReal,
    map_ofNat,Complex.ofReal_mul]
  linear_combination -(t:ℂ)^2/2 * ha'

theorem gram (z w : ℂ) :
    ⟪gen ha z,gen ha w⟫_ℂ = Complex.exp (conj z * w) := by
  have hzero := packet_inner ha 0 0
  rw [inner_self_eq_norm_sq_to_K] at hzero
  simp only [map_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
    Complex.exp_zero,mul_one] at hzero
  have hn : (↑‖packet ha 0‖ : ℂ) ≠ 0 := by exact_mod_cast packet_ne ha 0
  rw [gen,gen,inner_smul_left,inner_smul_right,packet_inner ha,← hzero,
    map_div₀,Complex.conj_ofReal,← Complex.exp_conj,map_div₀,map_neg,map_pow,map_ofNat]
  change _ * (_ * ((↑‖packet ha 0‖ : ℂ)^2 * _)) = _
  field_simp
  simp only [← Complex.exp_add]
  congr 1
  ring

theorem total (v : LineH) (hv : ∀ z, ⟪v,gen ha z⟫_ℂ = 0) : v = 0 := by
  have hb : b ≠ 0 := by norm_num [b]
  have he (z : ℂ) : overlap (transform a v) z = 0 := by
    have h := hv z
    rw [gen,inner_smul_right] at h
    have hz := (mul_eq_zero.mp h).resolve_left
      (div_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast packet_ne ha 0))
    apply mul_left_cancel₀ hb
    rw [coherent ha,unitPacket,inner_smul_right,hz]
    simp
  have h := resolution ha v
  simp_rw [he,integral_zero] at h
  simpa [hb] using h.symm

end Strichartz.Free.Gauss.Line.Fock.Basis
