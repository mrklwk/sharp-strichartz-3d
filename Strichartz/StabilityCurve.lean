module

public import Strichartz.StabilityNearest
import all Strichartz.StabilityNearest
public import Strichartz.StabilitySchwarz
import all Strichartz.StabilitySchwarz

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The growth bound for the Gaussian tangent curve in Section 9.
The parameters β and c represent the radial component and the bilinear
square v·v of the linear component. -/
noncomputable section
open Real Metric MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability
open Gauss

def quad (β c z : ℂ) := z*β - z^2*c/2

theorem quad_bound {β c z : ℂ} (h : ‖c‖ ≤ 1-‖β‖^2) (hz : ‖z‖ < 1) :
    ‖quad β c z‖ ≤ ‖z‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  have hh : ‖β‖ + ‖z‖*‖c‖/2 ≤ 1 := by
    linarith only [h,mul_le_mul_of_nonneg_right hz.le (norm_nonneg c),sq_nonneg (‖β‖-1)]
  linarith only [mul_le_mul_of_nonneg_left hh (norm_nonneg z)]

private theorem cross (x y : ℂ) :
    ‖x-y/2‖^2 + (conj (x-y/2) * y).re = ‖x‖^2 - ‖y‖^2/4 := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

def exponent (β c z : ℂ) :=
  (‖z‖^2*(1-‖β‖^2) + (conj (quad β c z) * (z^2*c)).re) / (1-‖quad β c z‖^2)

theorem growth {β c z : ℂ} (h : ‖c‖ ≤ 1-‖β‖^2) (hz : ‖z‖ < 1) :
    exp (exponent β c z) / (1-‖quad β c z‖^2) * (1-‖z‖^2) ≤ 1 := by
  have hq := quad_bound h hz
  have h₁ : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have h₂ : 0 < 1-‖quad β c z‖^2 := by nlinarith [norm_nonneg (quad β c z)]
  have e := cross (z*β) (z^2*c)
  rw [norm_mul,mul_pow] at e
  have h₃ : exponent β c z ≤ 1 - (1-‖z‖^2)/(1-‖quad β c z‖^2) := by
    rw [exponent,le_sub_iff_add_le,← add_div,div_le_iff₀ h₂]
    unfold quad
    linarith only [e,sq_nonneg ‖z^2*c‖]
  have hlog := log_le_sub_one_of_pos (div_pos h₁ h₂)
  have h₄ : exp (exponent β c z + log ((1-‖z‖^2)/(1-‖quad β c z‖^2))) ≤ exp 0 :=
    exp_le_exp.mpr (by linarith only [h₃,hlog])
  rw [exp_add,exp_log (div_pos h₁ h₂),exp_zero] at h₄
  rw [div_mul_eq_mul_div,← mul_div_assoc] at *
  exact h₄

/-- Data required from the Gaussian integral and the tangent frame.
The curve need only have the specified norm on the unit disk. -/
structure Curve (g : PlaneH) (U B : ℝ) where
  K : ℂ → PlaneH
  β : ℂ
  c : ℂ
  bound : ‖c‖ ≤ 1-‖β‖^2
  holomorphic : DifferentiableOn ℂ (fun z => ⟪g,K z⟫_ℂ) (ball 0 1)
  packet : ∀ z : ℂ, ‖z‖ < 1 → ∃ (a : ℂ) (p : PlaneH) (b : ℂ),
    Width a p ∧ K z = b • p
  norm : ∀ z : ℂ, ‖z‖ < 1 →
    ‖K z‖^2 = exp (exponent β c z) / (1-‖quad β c z‖^2)
  value : ‖⟪g,K 0⟫_ℂ‖^2 = U
  tangent : ‖deriv (fun z => ⟪g,K z⟫_ℂ) 0‖^2 = B

theorem Curve.estimate {g : PlaneH} {m U B : ℝ} (C : Curve g U B) (hm : below g m) :
    B ≤ 4*(m-U) := by
  conv_lhs => rw [← C.tangent]
  conv_rhs => rw [← C.value]
  apply disk_tangent C.holomorphic
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  obtain ⟨a,p,b,hp,he⟩ := C.packet z hz'
  have h := growth C.bound hz'
  rw [← C.norm z hz',he,norm_smul,hp.1,mul_one] at h
  rw [he,inner_smul_right,norm_mul,mul_pow,mul_right_comm]
  have hm' : ‖⟪g,p⟫_ℂ‖^2 ≤ m := hm hp
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ((one_mul _).trans_le hm')

/-- If the frame identities hold in the low deficit range, all the required
integrals are nonzero and hence integrable. Pointwise holomorphic probes give
the remaining tangent bound. -/
theorem Frame.of_curves {g : PlaneH} {m : ℝ} {C : ℕ → ℝ}
    {α : Type} [MeasurableSpace α] {ν : Measure α} {U B : α → ℝ}
    (hd : D g < 29/200) (hm : below g m) (hc : Compression (D g) C)
    (hp : ∀ᵐ x ∂ν, Nonempty (Curve g (U x) (B x)))
    (e5 : (∫ x, U x ^ 5 ∂ν) = C 5/75)
    (e6 : (∫ x, U x ^ 6 ∂ν) = C 6/144)
    (eb : 6*(∫ x, U x ^ 5 * B x ∂ν) = 3*(∫ x, U x ^ 6 ∂ν)) :
    Frame ν U B C m := by
  obtain ⟨h5,h6⟩ := hc.lower hd
  have h6' : 0 < C 6 := (mul_pos h5 (by linarith only [hd])).trans_le h6
  refine ⟨?_,?_,?_,?_,?_,e5,e6,eb⟩
  · filter_upwards [hp] with x hx
    obtain ⟨P⟩ := hx
    exact (sq_nonneg _).trans_eq P.value
  · filter_upwards [hp] with x hx
    obtain ⟨P⟩ := hx
    exact P.estimate hm
  · by_contra h
    rw [integral_undef h] at e5
    linarith
  · by_contra h
    rw [integral_undef h] at e6
    linarith
  · by_contra h
    rw [integral_undef h,e6] at eb
    linarith

end Strichartz.Free.Stability
