module

public import Strichartz.Packet
import all Strichartz.Packet
public import Mathlib.Analysis.InnerProductSpace.Dual
import all Mathlib.Analysis.InnerProductSpace.Dual

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The explicit exponential family in the equality statement

The complex quadratic coefficient has positive real part. The linear
coefficient is a real-linear functional with complex values, so it allows
independent real and imaginary vectors. The L² normalization accounts
for the modulus of the leading constant.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free

def ExponentialGaussian (f : H) : Prop :=
  ∃ (C a : ℂ) (b : R3 →L[ℝ] ℂ), C ≠ 0 ∧ 0 < a.re ∧
    ∀ᵐ x ∂volume, f x = C * Complex.exp (-a*(↑‖x‖:ℂ)^2/2 + b x)

namespace Gauss

private def quad (r t : ℝ) : ℂ := ↑(r^2) / (1 + ↑(2*t)*Complex.I)

private theorem denom_ne (t : ℝ) : (1:ℂ) + ↑(2*t)*Complex.I ≠ 0 := by
  intro he
  have h := congrArg Complex.re he
  simp at h

private theorem quad_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 < (quad r t).re := by
  have hn := Complex.normSq_pos.mpr (denom_ne t)
  rw [quad,Complex.div_re,← add_div]
  apply div_pos _ hn
  simp [sq]
  positivity

private theorem quad_surj {a : ℂ} (ha : 0 < a.re) :
    ∃ r t : ℝ, 0 < r ∧ quad r t = a := by
  let r := √(a.re + a.im^2/a.re)
  let t := -(a.im/a.re)/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 = a.re + a.im^2/a.re := Real.sq_sqrt (by positivity)
  refine ⟨r,t,hr,?_⟩
  rw [quad,div_eq_iff (denom_ne t),hr']
  apply Complex.ext <;> simp [t,sq] <;> field_simp <;> ring

private def linearPart (a : ℂ) (p z : R3) : R3 →L[ℝ] ℂ :=
  ((2*π:ℂ)*Complex.I) • (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ R3 p)) -
    a • (Complex.ofRealCLM.comp (InnerProductSpace.toDual ℝ R3 z))

private theorem linearPart_apply (a : ℂ) (p z x : R3) :
    linearPart a p z x =
      (2*π:ℂ)*Complex.I * ↑(inner ℝ p x) - a * ↑(inner ℝ z x) := rfl

private theorem linearPart_surj {a : ℂ} (ha : 0 < a.re) (b : R3 →L[ℝ] ℂ) :
    ∃ p z : R3, linearPart a p z = b := by
  let u := (InnerProductSpace.toDual ℝ R3).symm (Complex.reCLM.comp b)
  let v := (InnerProductSpace.toDual ℝ R3).symm (Complex.imCLM.comp b)
  have hu (x : R3) : inner ℝ u x = (b x).re := InnerProductSpace.toDual_symm_apply
  have hv (x : R3) : inner ℝ v x = (b x).im := InnerProductSpace.toDual_symm_apply
  let z := (-a.re⁻¹) • u
  let p := (2*π)⁻¹ • (v + a.im • z)
  refine ⟨p,z,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rw [linearPart_apply]
  have hp : inner ℝ p x = (2*π)⁻¹ * ((b x).im + a.im * inner ℝ z x) := by
    rw [show p = (2*π)⁻¹ • (v + a.im • z) from rfl,real_inner_smul_left,
      inner_add_left,real_inner_smul_left,hv]
  have hz : inner ℝ z x = -a.re⁻¹ * (b x).re := by
    rw [show z = (-a.re⁻¹) • u from rfl,real_inner_smul_left,hu]
  rw [hp,hz]
  have hπ := pi_pos
  apply Complex.ext <;> simp <;> field_simp
  ring

private def prefactor (r t : ℝ) (z : R3) : ℂ :=
  ↑(r^(3/2:ℝ)) * (factor * amplitude (width t)) *
    Complex.exp (-quad r t*(↑‖z‖:ℂ)^2/2)

private theorem prefactor_ne {r : ℝ} (hr : 0 < r) (t : ℝ) (z : R3) :
    prefactor r t z ≠ 0 := by
  have hf : factor ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (amplitude_ne 0)
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (mul_ne_zero hf (amplitude_ne t))) (Complex.exp_ne_zero _)

private theorem complete_square {r : ℝ} (hr : 0 < r) (t : ℝ) (z x : R3) :
    -(π:ℂ)^2 * (↑‖r • x + r • z‖ : ℂ)^2 / width t =
      -quad r t*(↑‖z‖:ℂ)^2/2 - quad r t*(↑‖x‖:ℂ)^2/2 -
        quad r t * ↑(inner ℝ z x) := by
  rw [← smul_add,norm_smul,Real.norm_of_nonneg hr.le,← Complex.ofReal_pow (r * ‖x + z‖),mul_pow,
    norm_add_sq_real,real_inner_comm x z]
  have hπ := Complex.ofReal_ne_zero.mpr pi_pos.ne'
  have hn := denom_ne t
  unfold quad width
  push_cast at hn ⊢
  field_simp
  ring

private theorem move_formula {r : ℝ} (hr : 0 < r) (t : ℝ) (p z : R3) (c : ℂ) :
    move r p (r • z) c (flow t gaussian) =ᵐ[volume] fun x =>
      (c * prefactor r t z) *
        Complex.exp (-quad r t*(↑‖x‖:ℂ)^2/2 + linearPart (quad r t) p z x) := by
  filter_upwards [move_congr hr p (r • z) c (gaussian_flow t)] with x hx
  rw [hx,move,carrier,complete_square hr,linearPart_apply,prefactor]
  simp only [sub_eq_add_neg,Complex.exp_add,neg_mul,neg_div]
  push_cast
  rw [show (2*π:ℂ)*↑(inner ℝ p x)*Complex.I =
    (2*π:ℂ)*Complex.I*↑(inner ℝ p x) by ring]
  ring

end Gauss

open Gauss

theorem Gaussian.exponential {f : H} (h : Gaussian f) : ExponentialGaussian f := by
  obtain ⟨r,t,p,q,c,hr,hc,hf⟩ := h
  let z := r⁻¹ • q
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  refine ⟨c * prefactor r t z,quad r t,linearPart (quad r t) p z,
    mul_ne_zero hc' (prefactor_ne hr t z),quad_pos hr t,?_⟩
  have hm := move_formula hr t p z c
  rw [show r • z = q from smul_inv_smul₀ hr.ne' q] at hm
  exact hf.trans hm

theorem ExponentialGaussian.gaussian {f : H} (h : ExponentialGaussian f) (hf : ‖f‖ = 1) :
    Gaussian f := by
  obtain ⟨C,a,b,_,ha,he⟩ := h
  obtain ⟨r,t,hr,rfl⟩ := quad_surj ha
  obtain ⟨p,z,rfl⟩ := linearPart_surj ha b
  let g := wave hr t p (r • z) 1
  have hg : Gaussian g := ⟨r,t,p,r • z,1,hr,norm_one,wave_ae hr t p (r • z) 1⟩
  let c := C / prefactor r t z
  have hc : c * prefactor r t z = C := div_mul_cancel₀ _ (prefactor_ne hr t z)
  have hfg : f = c • g := by
    apply Lp.ext
    filter_upwards [he,Lp.coeFn_smul c g,
      (wave_ae hr t p (r • z) 1).trans (move_formula hr t p z 1)] with x hx hsm hgm
    rw [hx,hsm,Pi.smul_apply,smul_eq_mul]
    change g x = _ at hgm
    rw [hgm,one_mul,← mul_assoc,hc]
  have hu : ‖c‖ = 1 := by
    rw [hfg,norm_smul,hg.unit,mul_one] at hf
    exact hf
  refine ⟨r,t,p,r • z,c,hr,hu,?_⟩
  rw [hfg]
  filter_upwards [Lp.coeFn_smul c g,wave_ae hr t p (r • z) 1] with x hsm hgm
  change g x = _ at hgm
  rw [hsm,Pi.smul_apply,smul_eq_mul,hgm,move,move]
  ring

theorem gaussian_iff_exponential {f : H} (hf : ‖f‖ = 1) :
    Gaussian f ↔ ExponentialGaussian f :=
  ⟨Gaussian.exponential,fun h => h.gaussian hf⟩

end Strichartz.Free
