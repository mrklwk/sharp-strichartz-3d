module

public import Strichartz.SixInsertion
import all Strichartz.SixInsertion
public import Strichartz.SixEnergy
import all Strichartz.SixEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Recovering total momentum and energy from X and s. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Six
open Strichartz.Free.Six

def combine (k : ℝ) (X : Plane₂) (s : ℝ) : Phase :=
  WithLp.toLp 2 (√k • X,-2*π*(‖X‖^2 + 2*s))

theorem recover {k : ℝ} (hk : 0 < k) (M : Phase) :
    combine k (coord k M).1 (coord k M).2 = M := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact smul_inv_smul₀ (sqrt_pos.mpr hk).ne' _
  · change -2*π*(‖(coord k M).1‖^2+2*((energy M-‖(coord k M).1‖^2)/2)) = M.ofLp.2
    rw [show ∀ a b : ℝ, a+2*((b-a)/2) = b by intros; ring]
    exact mul_inv_cancel_left₀ (by positivity : -2*π ≠ 0) _

theorem dist_combine {k : ℝ} (hk : 0 < k) (X y : Plane₂) (s : ℝ) :
    distSq k (combine k X s) y = ‖X-√k • y‖^2 + 2*s := by
  have h : energy (combine k X s) = ‖X‖^2 + 2*s :=
    inv_mul_cancel_left₀ (by positivity : -2*π ≠ 0) _
  rw [distSq,h,norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,
    Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hk.le]
  change ‖X‖^2 + 2*s-2*⟪√k • X,y⟫_ℝ+k*‖y‖^2 = _
  rw [real_inner_smul_left]
  ring

theorem normalization (n : ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    √(a/π) * √((2*a)^(n+2)*s^(n+1) / ((n+1).factorial:ℝ)) =
      √(rho (n+1) s) * (√(a/π))^(n+3) := by
  apply (sq_eq_sq₀ (by positivity) (mul_nonneg (sqrt_nonneg _) (by positivity))).mp
  rw [mul_pow _ _ 2,mul_pow (√(rho (n+1) s)) _ 2,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (rho_pos _ hs).le,pow_right_comm _ (n+3) 2,Real.sq_sqrt (by positivity)]
  unfold rho
  rw [div_pow,mul_pow,mul_pow]
  rw [pow_succ a (n+2),pow_succ π (n+2)]
  field_simp

def groundAt (t : ℝ × ℝ) (p : PhaseSpace) (X : Plane₂) :=
  modulate p.2 X * Strichartz.Free.Six.gaussian (Strichartz.Free.Six.width t) (X-p.1)

theorem ground_eq (n : ℕ) {t : ℝ × ℝ} (ht : 0 < t.1) (p : PhaseSpace) (X : Plane₂)
    {s : ℝ} (hs : 0 < s) :
    groundAt t (√((n:ℝ)+3) • p) X * Radial.atom n 1 0 t.1 t.2 s =
      (↑√(rho (n+1) s):ℂ)*body (n+3) t p (combine (n+3) X s) := by
  let k := (n:ℝ)+3
  have hk : 0 < k := by unfold k; positivity
  have hm : modulate (√k • p).2 X = modulate p.2 (combine k X s).ofLp.1 := by
    change modulate (√k • p.2) X = modulate p.2 (√k • X)
    rw [modulate,modulate,real_inner_smul_left,real_inner_smul_right]
  have hd := dist_combine hk X p.1 s
  have he := congrArg Complex.ofReal (normalization n ht hs)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at he
  rw [groundAt,hm,Strichartz.Free.Six.gaussian,width_re,Radial.atom_eq,body,
    Nat.cast_add,Nat.cast_ofNat,hd]
  simp only [Prod.smul_fst,zero_mul,add_zero,Complex.ofReal_one,mul_one,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
  have hx (a x : ℂ) : -a*(x^2+2*s)/2 = -a*x^2/2 + -a*s := by ring
  rw [hx,Complex.exp_add]
  conv_rhs => rw [← mul_assoc,← mul_assoc,← mul_assoc,← he]
  unfold k Strichartz.Free.Six.width
  ring

end Strichartz.Free.Stability.Six
