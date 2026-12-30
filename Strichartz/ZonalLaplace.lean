module

public import Strichartz.PacketEnergy
import all Strichartz.PacketEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

@[expose] public section

/-! The Laplacian on polynomial kernels, defined by extraction of
the quadratic coefficient on each coordinate line. Only its linearity
and its values on polynomials will be used. -/
noncomputable section
open Finset Polynomial
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Zonal
open Tensor

def realize : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun p t := p.eval t
  map_add' _ _ := funext fun _ => eval_add
  map_smul' a p := funext fun t => eval_smul a p t

theorem recover : ∃ f : (ℝ → ℝ) →ₗ[ℝ] ℝ[X], f ∘ₗ realize = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  rw [LinearMap.ker_eq_bot]
  exact fun _ _ h => Polynomial.funext (fun t => congrFun h t)

def quad := (lcoeff ℝ 2).comp recover.choose

theorem quad_eval (p : ℝ[X]) : quad (fun t => p.eval t) = p.coeff 2 := by
  change (lcoeff ℝ 2) ((recover.choose ∘ₗ realize) p) = _
  rw [recover.choose_spec]
  rfl

def pol (a b c : ℝ) : ℝ[X] := C a + C b * X + C c * X^2

private theorem diag1 : antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
private theorem diag2 : antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := by decide

theorem jets (a b c : ℝ) (n : ℕ) :
    (pol a b c ^ n).coeff 0 = a^n ∧
    (pol a b c ^ n).coeff 1 = d1 n a*b ∧
    (pol a b c ^ n).coeff 2 = d1 n a*c + d2 n a*b^2/2 := by
  induction n with
  | zero => norm_num [d1,d2,coeff_one]
  | succ n ih =>
    have hp : (pol a b c).coeff 0 = a ∧ (pol a b c).coeff 1 = b ∧ (pol a b c).coeff 2 = c := by
      norm_num [pol,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
    rw [pow_succ,d1_succ,d2_succ]
    norm_num [coeff_mul,diag1,diag2,
      hp.1,hp.2.1,hp.2.2,ih.1,ih.2.1,ih.2.2,pow_succ a]
    <;> constructor <;> ring

theorem quad_prod (a b c u v : ℝ) (k d : ℕ) :
    quad (fun t => (a + b*t + c*t^2)^k * (u + v*t)^d) =
      (d1 k a*c + d2 k a*b^2/2)*u^d + d1 k a*b * (d1 d u*v) +
        a^k * (d2 d u*v^2/2) := by
  have h := quad_eval (pol a b c ^ k * pol u v 0 ^ d)
  have h₁ := jets a b c k
  have h₂ := jets u v 0 d
  rw [show (fun t => (a + b*t + c*t^2)^k * (u + v*t)^d) =
    (fun t => eval t (pol a b c ^ k * pol u v 0 ^ d)) by ext t; simp [pol],h]
  norm_num [coeff_mul,diag1,diag2,
    h₁.1,h₁.2.1,h₁.2.2,h₂.1,h₂.2.1,h₂.2.2]
  <;> ring

def axis : Fin 3 → R3 := ![coord ((1,0),0),coord ((0,1),0),coord ((0,0),1)]

theorem axis_dot (i : Fin 3) (y : R3) : ⟪axis i,y⟫_ℝ = xyz y i := by
  rw [← dot]
  fin_cases i <;> simp [axis,xyz,coord,Fin.sum_univ_succ]

def R (x : R3) := ‖x‖^2

theorem shift (x : R3) (i : Fin 3) (t : ℝ) :
    R (x+t • axis i) = R x + 2*xyz x i*t + 1*t^2 := by
  have h : xyz (axis i) i = 1 := by fin_cases i <;> simp [axis,xyz,coord]
  simp only [R,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (axis i) x,axis_dot,h]
  ring

abbrev V := R3 → ℝ

def lap : V →ₗ[ℝ] V where
  toFun f x := ∑ i : Fin 3, 2*quad (fun t => f (x+t • axis i))
  map_add' f g := by
    funext x
    change (∑ i : Fin 3, 2*quad ((fun t => f (x+t • axis i)) + (fun t => g (x+t • axis i)))) = _
    simp [mul_add,sum_add_distrib]
  map_smul' a f := by
    funext x
    change (∑ i : Fin 3, 2*quad (a • (fun t => f (x+t • axis i)))) = _
    simp [mul_sum,mul_left_comm]

theorem d1_mul (k : ℕ) (p : ℝ) : d1 k p * p = (k:ℝ)*p^k := by
  cases k <;> simp [d1,pow_succ,mul_assoc]

theorem d2_mul (k : ℕ) (p : ℝ) : d2 k p * p = ((k:ℝ)-1)*d1 k p := by
  cases k with
  | zero => simp [d2,d1]
  | succ k =>
    rw [d2_succ,d1_succ,Nat.cast_succ]
    cases k with
    | zero => simp [d2,d1]
    | succ k =>
      rw [show d2 (k+1) p * p = (k:ℝ)*d1 (k+1) p by
        cases k <;> simp [d2,d1,pow_succ] <;> ring]
      simp only [d1,Nat.add_sub_cancel,pow_succ,Nat.cast_succ]
      ring

theorem square_sum (x : R3) : ∑ i, xyz x i ^ 2 = R x := by
  simp only [sq,dot,R,real_inner_self_eq_norm_sq]

set_option maxHeartbeats 800000 in
theorem lap_power (k d : ℕ) (x y : R3) :
    lap (fun z => R z^k * ⟪z,y⟫_ℝ^d) x =
    (4*(k:ℝ)+4*d+2)*d1 k (R x)*⟪x,y⟫_ℝ^d + R x^k * (d2 d ⟪x,y⟫_ℝ*R y) := by
  change (∑ i : Fin 3, 2*quad (fun t => R (x+t • axis i)^k * ⟪x+t • axis i,y⟫_ℝ^d)) = _
  simp only [shift,inner_add_left,real_inner_smul_left,axis_dot,mul_comm _ (xyz y _)]
  simp only [quad_prod]
  have aux (i : Fin 3) : 2 * ((d1 k (R x)*1+d2 k (R x)*(2*xyz x i)^2/2)*⟪x,y⟫_ℝ^d +
      d1 k (R x)*(2*xyz x i)*(d1 d ⟪x,y⟫_ℝ*xyz y i) +
      R x^k*(d2 d ⟪x,y⟫_ℝ * xyz y i^2 / 2)) =
      2*d1 k (R x)*⟪x,y⟫_ℝ^d + 4*d2 k (R x)*⟪x,y⟫_ℝ^d * xyz x i^2 +
      4*d1 k (R x)*d1 d ⟪x,y⟫_ℝ * (xyz x i*xyz y i) +
      R x^k*d2 d ⟪x,y⟫_ℝ * xyz y i^2 := by ring
  simp only [aux,sum_add_distrib,← mul_sum,square_sum,dot,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  linear_combination 4 * ⟪x,y⟫_ℝ^d * d2_mul k (R x) + 4*d1 k (R x)*d1_mul d ⟪x,y⟫_ℝ

end Strichartz.Free.Gauss.Zonal
