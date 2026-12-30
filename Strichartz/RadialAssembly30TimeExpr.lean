module

public import Strichartz.RadialAssembly30Endpoint
import all Strichartz.RadialAssembly30Endpoint
public import Strichartz.RadialPolynomial30Expression
import all Strichartz.RadialPolynomial30Expression

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact expression tree for every radial time polynomial. Its only
inputs are enclosed scalar constants; the time variable is recentered. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
open TwoArcs
local instance : Add (Expr 24) := ⟨Expr.add⟩
local instance : Neg (Expr 24) := ⟨Expr.neg⟩
local instance : Sub (Expr 24) := ⟨fun a b => Expr.add a (Expr.neg b)⟩
local instance : Mul (Expr 24) := ⟨Expr.mul⟩
local instance : Pow (Expr 24) ℕ := ⟨Expr.pow⟩
local instance (n : ℕ) : OfNat (Expr 24) n := ⟨Expr.rational n⟩

@[simp] theorem eval_subtract (v : Fin 24 → ℝ) (u : ℝ) (a b : Expr 24) :
    (a - b).eval v u = a.eval v u - b.eval v u := by
  change (Expr.add a (.neg b)).eval v u = _
  rw [Expr.eval, Expr.eval, sub_eq_add_neg]

@[simp] theorem eval_power (v : Fin 24 → ℝ) (u : ℝ) (a : Expr 24) (n : ℕ) :
    (a ^ n).eval v u = (a.eval v u) ^ n := by
  change (Expr.pow a n).eval v u = _
  rw [Expr.eval]

abbrev Q (q : ℚ) : Expr 24 := .rational q
abbrev V (i : Fin 24) : Expr 24 := .atom i

def values (r : TimeRow) (tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ : ℝ) : Fin 24 → ℝ :=
  ![r.a,r.β,r.j,r.p,r.p⁻¹^2,r.q₁,r.q₀⁻¹^2,r.coefficients.c₀,
    r.coefficients.c₁,r.coefficients.c₂,r.coefficients.c₃,r.coefficients.c₄,
    Z,2*tc/(3*Z^2),tc,δ,k,S,I₁,I₂,J₁,J₂,E₁,E₂]

def time : Expr 24 := V 14+V 15*.variable
def w : Expr 24 := 1+time^2
def radius : Expr 24 := 1-V 0*w
def amp : Expr 24 := 2*time*radius*(1-V 2)
def square : Expr 24 := V 2^2*radius^2
def H : Expr 24 := (1-V 2^2)*radius^2-V 7*amp+V 1*w^2
def D : Expr 24 := Q (269/375)*H+Q (112867/300000)*(2*V 8*V 5*amp+2*V 3*square)
def L : Expr 24 := Q (112867/300000)*(V 10*V 6*amp+V 4*square)
def X : Expr 24 := Q (112867/300000)*(2*V 9*V 5*amp+2*V 3*time^2)
def M : Expr 24 := Q (112867/300000)*V 11*Q (805/1000)*V 6*amp
def J : Expr 24 := D+L+M+H*Q (1/3)+Q (112867/300000)*V 4*time^2*Q (1/3)-
  Q (999999/1000000)*((1-V 0)^2+V 1)*(V 12+V 13*(time-V 14))
def adjustedJ : Expr 24 := J+amp*(V 16*V 17-V 18-V 19-V 22-V 23)
def adjustedD : Expr 24 := D-amp*(V 21*Q (1000/439))
def adjustedL : Expr 24 := L+Q (3/2)*((H*Q (1/3)+M)*Q (46/100)-amp*V 20)

variable (r : TimeRow) (tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ u : ℝ)
local notation "v" => values r tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂
local notation "t" => tc+δ*u

@[simp] theorem eval_time : time.eval v u=t := by simp [time,Expr.eval,values]
@[simp] theorem eval_w : w.eval v u=1+t^2 := by simp [w,Expr.eval,eval_subtract,eval_power,eval_time]
@[simp] theorem eval_radius : radius.eval v u=r.radius t := by
  simp only [radius,Expr.eval,eval_subtract,eval_w]
  simp [values,TimeRow.radius,sub_eq_add_neg]
@[simp] theorem eval_amp : amp.eval v u=r.amp t := by
  simp only [amp,Expr.eval,eval_subtract,eval_time,eval_radius]
  simp [values,TimeRow.amp,sub_eq_add_neg]
@[simp] theorem eval_square : square.eval v u=r.square t := by
  simp only [square,Expr.eval,eval_power,eval_radius]
  simp [values,TimeRow.square]
@[simp] theorem eval_H : H.eval v u=r.H t := by
  simp only [H,Expr.eval,eval_subtract,eval_power,eval_radius,eval_amp,eval_w]
  simp [values,TimeRow.H,sub_eq_add_neg]
@[simp] theorem eval_D : D.eval v u=r.D t := by
  simp only [D,Expr.eval,eval_H,eval_amp,eval_square]
  simp [values,TimeRow.D,TwoArcs.α]
@[simp] theorem eval_L : L.eval v u=r.L t := by
  simp only [L,Expr.eval,eval_amp,eval_square]
  simp [values,TimeRow.L,TwoArcs.α]
@[simp] theorem eval_X : X.eval v u=r.X t := by
  simp only [X,Expr.eval,eval_power,eval_amp,eval_time]
  simp [values,TimeRow.X,TwoArcs.α]
@[simp] theorem eval_M : M.eval v u=r.M t := by
  simp only [M,Expr.eval,eval_amp]
  simp [values,TimeRow.M,TwoArcs.α]
@[simp] theorem eval_J : J.eval v u=r.J tc Z t := by
  simp only [J,Expr.eval,eval_subtract,eval_power,eval_D,eval_L,eval_M,eval_H,eval_time]
  simp [values,TimeRow.J,TimeRow.rootTangent,TwoArcs.α]
  <;> ring
@[simp] theorem eval_adjustedJ : adjustedJ.eval v u=r.adjustedJ tc Z t k S I₁ I₂ E₁ E₂ := by
  simp only [adjustedJ,Expr.eval,eval_subtract,eval_J,eval_amp]
  simp [values,TimeRow.adjustedJ,sub_eq_add_neg]
@[simp] theorem eval_adjustedD : adjustedD.eval v u=r.adjustedD t J₂ := by
  simp only [adjustedD,Expr.eval,eval_subtract,eval_D,eval_amp]
  simp [values,TimeRow.adjustedD,div_eq_mul_inv] <;> ring <;> simp
@[simp] theorem eval_adjustedL : adjustedL.eval v u=r.adjustedL t J₁ := by
  simp only [adjustedL,Expr.eval,eval_subtract,eval_L,eval_H,eval_M,eval_amp]
  simp [values,TimeRow.adjustedL]
  <;> ring

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
