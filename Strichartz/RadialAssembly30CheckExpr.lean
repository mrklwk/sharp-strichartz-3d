module

public import Strichartz.RadialAssembly30TimeExpr
import all Strichartz.RadialAssembly30TimeExpr

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Executable polynomial certificates for all four endpoint modes and
both values of the line deficit. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
open TwoArcs Strichartz.ArcBounds
local instance : Add (Expr 24) := ⟨Expr.add⟩
local instance : Neg (Expr 24) := ⟨Expr.neg⟩
local instance : Sub (Expr 24) := ⟨fun a b => Expr.add a (Expr.neg b)⟩
local instance : Mul (Expr 24) := ⟨Expr.mul⟩
local instance : Pow (Expr 24) ℕ := ⟨Expr.pow⟩
local instance (n : ℕ) : OfNat (Expr 24) n := ⟨Expr.rational n⟩

def lower (t : Expr 24) : Expr 24 := Q (439/1000)*(1-Q (639/1000)*(1+t^2))
def upper : Expr 24 := Q (29/200)
def half (J B X D : Expr 24) : Expr 24 := -J+B*D-X*Q (1/2)
def planar (t J B X D : Expr 24) : Expr 24 :=
  (-J+B*D)*(2*t^2*(1+t^2))-X*(D+Q (3/2)*t^4)
def pair (t J B X D : Expr 24) : Expr 24 := (-J+B*D)*(9*t^2)-X*(7*D)
def cross (t J B X : Expr 24) : Expr 24 := -J*(10+28*t^2)+27*B*t^4-21*X*t^2

def formulas (mode : Fin 4) (t J B X : Expr 24) : List (Expr 24) :=
  match mode.val with
  | 0 => [half J B X (lower t),half J B X upper]
  | 1 => [planar t J B X (lower t),planar t J B X upper]
  | 2 => [pair t J B X (lower t),pair t J B X upper]
  | _ => [pair t J B X (lower t),planar t J B X upper,cross t J B X]

theorem eval_formulas (mode : Fin 4) (t J B X : Expr 24) (v : Fin 24 → ℝ) (u : ℝ) :
    (formulas mode t J B X).map (Expr.eval v u)=
      checkValues mode (t.eval v u) (J.eval v u) (B.eval v u) (X.eval v u) := by
  fin_cases mode <;>
    simp [formulas,checkValues,half,planar,pair,cross,lower,upper,Expr.eval,
      ArcBounds.lo,ArcBounds.hi,sub_eq_add_neg,div_eq_mul_inv]

def adjustedIntercept (edge : Bool) : Expr 24 :=
  if edge then adjustedJ-adjustedL*Q (104/1000) else adjustedJ

def expressions (mode : Fin 4) (edge : Bool) : List (Expr 24) :=
  formulas mode time (adjustedIntercept edge) adjustedD X

def check (v : Fin 24 → Interval) (mode : Fin 4) (edge : Bool) : Bool :=
  (expressions mode edge).all (fun e => e.check v)

theorem check_sound {mode : Fin 4} {edge : Bool} {v : Fin 24 → Interval} {a : Fin 24 → ℝ}
    (hv : ∀i,(v i).Contains (a i)) (hc : check v mode edge=true) {u : ℝ} (hu : |u|≤1) :
    Checks (time.eval a u) ((adjustedIntercept edge).eval a u) (adjustedD.eval a u) (X.eval a u) := by
  apply checks_of_values (mode:=mode)
  intro x hx
  rw [←eval_formulas mode time (adjustedIntercept edge) adjustedD X a u] at hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have hcheck : e.check v=true := (List.all_eq_true.mp hc) e he
  exact e.check_sound hv hcheck hu

theorem endpoints_sound (r : TimeRow) (tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ : ℝ)
    {v : Fin 24 → Interval} {mode : Fin 4}
    (hv : ∀i,(v i).Contains (values r tc δ Z k S I₁ I₂ J₁ J₂ E₁ E₂ i))
    (hz : check v mode false=true) (he : check v mode true=true) {u : ℝ} (hu : |u|≤1) :
    Checks (tc+δ*u) (r.adjustedJ tc Z (tc+δ*u) k S I₁ I₂ E₁ E₂)
      (r.adjustedD (tc+δ*u) J₂) (r.X (tc+δ*u)) ∧
    Checks (tc+δ*u) (r.adjustedJ tc Z (tc+δ*u) k S I₁ I₂ E₁ E₂-r.adjustedL (tc+δ*u) J₁*(104/1000))
      (r.adjustedD (tc+δ*u) J₂) (r.X (tc+δ*u)) := by
  have hz' := check_sound hv hz hu
  have he' := check_sound hv he hu
  constructor
  · simpa only [adjustedIntercept,Bool.false_eq_true,if_false,eval_time,eval_adjustedJ,eval_adjustedD,eval_X] using hz'
  · simpa [adjustedIntercept,Expr.eval,eval_time,eval_adjustedJ,eval_adjustedL,eval_adjustedD,eval_X,sub_eq_add_neg] using he'

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeExpr
