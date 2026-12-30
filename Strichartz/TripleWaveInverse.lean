module

public import Strichartz.TripleLine
import all Strichartz.TripleLine

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The inverse Fourier transform of a Gaussian character on the line
is a constant multiple of a complex Gaussian with strict decay. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace Strichartz.TripleBlock
open Strichartz.Free Gauss.Line.Fock

set_option maxHeartbeats 1500000

private theorem inverse_eval {b : ℂ} (hb : b.re < 0) (l : ℝ) (x : ℝ) :
    𝓕⁻ (fun t : ℝ => Complex.exp (b*(↑t:ℂ)^2 + ((l:ℂ)*Complex.I)*↑t + 0)) x =
    (((π:ℂ)/ -b)^(1/2:ℂ) * Complex.exp ((l:ℂ)^2/(4*b))) *
      Complex.exp (((l:ℂ)*π/b)*↑x + ((π:ℂ)^2/b)*(↑x:ℂ)^2) := by
  let r := ((l:ℂ)+2*π*↑x)*Complex.I
  rw [Real.fourierInv_eq']
  calc
    _ = ∫ t : ℝ, Complex.exp (b*(↑t:ℂ)^2 + r*↑t + 0) := by
      apply integral_congr_ae
      filter_upwards with t
      rw [smul_eq_mul,←Complex.exp_add,show inner ℝ t x = x*t from rfl]
      congr 1
      unfold r
      push_cast
      ring
    _ = _ := by
      rw [integral_cexp_quadratic hb,mul_assoc,←Complex.exp_add]
      congr 2
      unfold r
      rw [mul_pow,Complex.I_sq]
      ring

theorem inverse_character {p : LineH} (hp : p ∈ Collision.generators ℝ) :
    ∃ C A B : ℂ, B.re < 0 ∧ ∀ᵐ t : ℝ ∂volume,
      p t = C * Complex.exp (A*↑t + B*(↑t:ℂ)^2) := by
  obtain ⟨u,⟨w,hw⟩,rfl⟩ := hp
  let l := w.ofLp.1
  let b : ℂ := -1 + ↑(-2*π*w.ofLp.2) * Complex.I
  have hb : b.re < 0 := by simp [b]
  have hne : b ≠ 0 := by intro he; rw [he,Complex.zero_re] at hb; exact lt_irrefl _ hb
  have he : ⇑u =ᵐ[volume] fun t : ℝ =>
      Complex.exp (b*(↑t:ℂ)^2 + ((l:ℂ)*Complex.I)*↑t + 0) := by
    filter_upwards [hw] with t ht
    rw [ht,gaussianChar,collisionWeight_momentum,Complex.ofReal_exp,←Complex.exp_add,
      momentum,WithLp.prod_inner_apply]
    simp only [show ∀ x y : ℝ, inner ℝ x y = y*x by intros; rfl, WithLp.ofLp_toLp]
    congr 1
    unfold b l
    rw [Real.norm_eq_abs,sq_abs]
    push_cast
    ring
  have hi := integrable_cexp_quadratic' hb ((l:ℂ)*Complex.I) 0
  refine ⟨((π:ℂ)/ -b)^(1/2:ℂ) * Complex.exp ((l:ℂ)^2/(4*b)),(l:ℂ)*π/b,
    (π:ℂ)^2/b,?_,?_⟩
  · rw [Complex.div_re,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,zero_div,add_zero]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hb)
      (Complex.normSq_pos.mpr hne)
  filter_upwards [Collision.inverse_fourier_ae u he hi] with t ht
  exact ht.trans (inverse_eval hb l t)

end Strichartz.TripleBlock
