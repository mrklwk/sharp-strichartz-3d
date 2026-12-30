module

public import Strichartz.SharpGaussDiff
import all Strichartz.SharpGaussDiff
public import Strichartz.Packet
import all Strichartz.Packet

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exponential differences in the physical Hilbert space

Identify both integrals directly with the corresponding Hilbert space
quantities. The perturbation formulas only need to hold almost everywhere.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
variable {g v w : H} {T : R3 → ℂ} {t : ℝ}

theorem stepE (hv : ∀ᵐ x ∂volume, v x = g x * Complex.exp (↑t*T x)) :
    (∫ x, ‖g x‖^2 * ‖E t (T x)‖^2) = ‖v-g‖^2/t^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_div]
  apply integral_congr_ae
  filter_upwards [hv,Lp.coeFn_sub v g] with x hx hsub
  rw [real_inner_self_eq_norm_sq,hsub,Pi.sub_apply,hx]
  rw [E,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ← mul_div_assoc,← mul_pow,← norm_mul,mul_sub,mul_one]

theorem stepD (hv : ∀ᵐ x ∂volume, v x = g x * Complex.exp (↑t*T x))
    (hw : ∀ᵐ x ∂volume, w x = g x * Complex.exp (↑t*(-T x)))
    (ht : t ≠ 0) (u : H) :
    (∫ x, ⟪u x,g x⟫_ℂ * D t (T x)) =
      (⟪u,v-g⟫_ℂ + ⟪u,w-g⟫_ℂ) / (↑(t^2):ℂ) := by
  rw [← inner_add_right,L2.inner_def,← integral_div]
  apply integral_congr_ae
  filter_upwards [hv,hw,Lp.coeFn_add (v-g) (w-g),Lp.coeFn_sub v g,Lp.coeFn_sub w g]
    with x hx hy hsum hv' hw'
  rw [hsum,Pi.add_apply,hv',hw',Pi.sub_apply,Pi.sub_apply,hx,hy,D_eq ht,
    RCLike.inner_apply',RCLike.inner_apply',← mul_div_assoc]
  congr 1
  ring

end Strichartz.Free.Gauss
