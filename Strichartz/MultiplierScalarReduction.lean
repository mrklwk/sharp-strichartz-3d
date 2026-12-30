module

public import Strichartz.ReplaceApply
import all Strichartz.ReplaceApply

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar simplification of the integrated Gaussian multiplier. -/
noncomputable section
namespace Strichartz.Schmidt.Replace
set_option maxHeartbeats 1800000

def gramBound (t h u e y j D x M : ℝ) :=
  A*((q t (u/h^2))^2*(1-D)+(t/h)^2*y+2*q t (u/h^2)*(t/h)*j)+
  B*((q t (u/h^2))^2+(t/h)^2*e)+
  E*((1-D+t^2*x)/h^2-(1-D+(t/h)^2*y+2*(t/h)*j))+M

theorem gram_identity {t h u e y j D x : ℝ} (hh : h≠0)
    (hm : u=1-h^2) :
    gramBound t h u e y j D x ((H*u+t^2*(F*(1-e)-(F-H)*(1-u)*e/u))/h^2)=
      upper t (u/h^2) D x+2*(A*q t (u/h^2)-E)*t*j/h+
        t^2/h^2*((A-E)*y+(B-F)*e)-(F-H)*t^2*(e/u) := by
  unfold gramBound upper
  generalize q t (u/h^2)=Q
  rw [hm] at *
  field_simp
  ring

theorem gram_reduction {t h u e y j D x M Z : ℝ}
    (ht : 0≤t) (hh : 0<h) (hu : 0<u) (hm : u=1-h^2)
    (hy : y≤e/2) {I : ℝ} (hj : |j|≤I)
    (hM : M≤(H*u+t^2*(F*(1-e)-(F-H)*(1-u)*e/u))/h^2)
    (hZ : Z≤gramBound t h u e y j D x M) :
    Z≤upper t (u/h^2) D x+2*|A*q t (u/h^2)-E| *t*(I/h)+
      t^2*(e/u)*(u/h^2)*((A-E)/2+B-F)-(F-H)*t^2*(e/u) := by
  have hb : gramBound t h u e y j D x M ≤
      gramBound t h u e y j D x ((H*u+t^2*(F*(1-e)-(F-H)*(1-u)*e/u))/h^2) := by
    unfold gramBound
    exact add_le_add_right hM _
  rw [gram_identity hh.ne' hm] at hb
  have hc : (A*q t (u/h^2)-E)*j ≤ |A*q t (u/h^2)-E| *I :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left hj (abs_nonneg _)))
  have hc' := mul_le_mul_of_nonneg_left hc (show 0≤2*t/h by positivity)
  have hy' := mul_le_mul_of_nonneg_left hy
    (show 0≤t^2/h^2*(A-E) by unfold A E; positivity)
  have he : t^2*(e/u)*(u/h^2)=t^2/h^2*e := by
    field_simp
  rw [he]
  simp only [div_eq_mul_inv] at hc' hy' hb ⊢
  nlinarith only [hZ,hb,hc',hy']

end Strichartz.Schmidt.Replace
