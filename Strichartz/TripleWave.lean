module

public import Strichartz.TripleWaveInverse
import all Strichartz.TripleWaveInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The pairing of a shifted Hermite generating function with any
one-dimensional collision generator is an exponential of a quadratic.
The scalar absorbs the packet normalization and the constant term. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace Strichartz.TripleBlock
open Strichartz.Free Gauss.Line.Fock

set_option maxHeartbeats 1500000

private theorem packet_pair {a : ℂ} (ha : 0 < a.re) (c : ℂ)
    {p : LineH} {C A B : ℂ} (hB : B.re < 0)
    (hp : ∀ᵐ t : ℝ ∂volume, p t = C * Complex.exp (A*↑t + B*(↑t:ℂ)^2))
    (z : ℂ) :
    let b := conj B - a/2
    let l := conj A + c * (scale a:ℂ)
    ⟪p,packet ha (c+z)⟫_ℂ =
      conj C * (((π:ℂ)/ -b)^(1/2:ℂ) *
        Complex.exp (0-(l+(scale a:ℂ)*z)^2/(4*b))) := by
  have hb : (conj B - a/2).re < 0 := by
    simp only [Complex.sub_re,Complex.conj_re,Complex.div_ofNat_re]
    linarith only [ha,hB]
  dsimp only
  erw [←integral_cexp_quadratic hb _ 0,←integral_const_mul,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp,packet_ae ha (c+z)] with t ht hv
  rw [ht,hv,RCLike.inner_apply',Gauss.Line.Fock.kernel,map_mul,←Complex.exp_conj,
    mul_assoc,←Complex.exp_add]
  congr 2
  simp only [map_add,map_mul,map_pow,Complex.conj_ofReal,Complex.ofReal_mul]
  ring

private theorem exp_pair (b l s c z : ℂ) :
    Complex.exp (-z^2/2 - (c+conj c)*z) * Complex.exp (0-(l+s*z)^2/(4*b)) =
      Complex.exp (-(l^2/(4*b))) *
      Complex.exp ((-(c+conj c)-2*l*s/(4*b))*z + (-1/2-s^2/(4*b))*z^2) := by
  rw [←Complex.exp_add,←Complex.exp_add]
  congr 1
  ring

theorem line_wave {a : ℂ} (ha : 0 < a.re) (c : ℂ) {p : LineH}
    (hp : p ∈ Collision.generators ℝ) :
    ∃ C A B : ℂ, ∀ z : ℂ, ⟪p,Basis.shift ha c z⟫_ℂ = C * Complex.exp (A*z+B*z^2) := by
  obtain ⟨C,A,B,hB,hp'⟩ := inverse_character hp
  let b := conj B - a/2
  let s := (scale a:ℂ)
  let l := conj A+c*s
  refine ⟨(↑‖packet ha c‖:ℂ)⁻¹ * conj C * (((π:ℂ)/ -b)^(1/2:ℂ)) *
    Complex.exp (-(l^2/(4*b))),-(c+conj c)-2*l*s/(4*b),-1/2-s^2/(4*b),?_⟩
  intro z
  rw [Basis.shift,inner_smul_right,inner_smul_right,packet_pair ha c hB hp' z]
  calc
    _ = ((↑‖packet ha c‖:ℂ)⁻¹ * conj C * (((π:ℂ)/ -b)^(1/2:ℂ))) *
        (Complex.exp (-z^2/2-(c+conj c)*z) * Complex.exp (0-(l+s*z)^2/(4*b))) := by
      unfold b l s
      ring
    _ = _ := by rw [exp_pair,mul_assoc _ (Complex.exp (-(l^2/(4*b))))]

end Strichartz.TripleBlock
