module

public import Strichartz.StabilityCircle
import all Strichartz.StabilityCircle
public import Strichartz.SharpGaussSpectrumCos
import all Strichartz.SharpGaussSpectrumCos

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The k=2 high-degree estimate, with the actual circle moments integrated.
Since the moduli depend on one coordinate of the circle, one may parametrize
that coordinate by cosine on [0,π]. -/
noncomputable section
open Real MeasureTheory
namespace Strichartz.Free.Stability
open Gauss.Spectrum

def average (f : ℝ → ℝ) := π⁻¹ * ∫ t in (0:ℝ)..π, f t

private theorem average_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    average (fun x => f x + g x) = average f + average g := by
  rw [average,intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    mul_add]
  rfl

private theorem average_mul (c : ℝ) (n : ℕ) :
    average (fun x => c*cos x^n) = c*cosMoment n := by
  rw [average,intervalIntegral.integral_const_mul,cosMoment]
  ring

private theorem quartic_mean (A B : ℝ) (hB : B^2 = 3/16-A^2/3) :
    average (fun x => 1-21/4*(A+B*cos x)^2 + 8*(A+B*cos x)^4) ≤ 157/256 := by
  have he : (fun x => 1-21/4*(A+B*cos x)^2 + 8*(A+B*cos x)^4) =
      (fun x => (1-21/4*A^2+8*A^4)*cos x^0 +
        (32*A^3*B-21/2*A*B)*cos x^1 +
        (48*A^2*B^2-21/4*B^2)*cos x^2 +
        (32*A*B^3)*cos x^3 + (8*B^4)*cos x^4) := by
    funext x
    ring
  rw [he]
  have h2 : cosMoment 2 = 1/2 := by
    rw [cosMoment_step 0,cosMoment_zero]
    norm_num
  have h4 : cosMoment 4 = 3/8 := by
    rw [cosMoment_step 2,h2]
    norm_num
  have h3 : cosMoment 3 = 0 := cosMoment_odd 1
  simp (disch := fun_prop) only [average_add,average_mul,
    cosMoment_zero,cosMoment_one,h2,h3,h4]
  rw [show B^4 = (B^2)^2 by ring,hB]
  linarith only [mul_nonneg (sq_nonneg A) (sq_nonneg B),
    congrArg (fun z => A^2*z) hB,sq_nonneg A]

theorem slot_bound {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 10 ≤ a+b)
    {q A B : ℝ} {x y : ℝ → ℝ} (hq : 0 < q) (hq1 : q < 1) (hq' : ((a:ℝ)+b)*q = a)
    (hB : B^2 = 3/16-A^2/3) (hx : Continuous x) (hy : Continuous y)
    (hx' : ∀ t, 0 ≤ x t) (hy' : ∀ t, 0 ≤ y t)
    (he : ∀ t, q*x t^2+(1-q)*y t^2 = 1) (he' : ∀ t, q*x t^2-q = A+B*cos t) :
    average (fun t => x t^a*y t^b) ≤ 157/256 := by
  refine le_trans ?_ (quartic_mean A B hB)
  unfold average
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply intervalIntegral.integral_mono_on pi_pos.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t _
  have h := weighted_product ha hb hq hq1 hq' (hx' t) (hy' t) (he t)
  rw [he' t] at h
  exact h.trans (exp_quartic (by exact_mod_cast hn))

end Strichartz.Free.Stability
