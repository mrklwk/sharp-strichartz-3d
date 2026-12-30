module

public import Strichartz.RadialPolynomial30Algebra
import all Strichartz.RadialPolynomial30Algebra

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Polynomial expressions with enclosed real constants. The same proved
evaluator is used for every time interval and both deficit endpoints. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
namespace Polynomial
open Strichartz.ArcBounds

theorem Tracks.scale {p : List Interval} {f : ℝ → ℝ} {a : Interval} {b : ℝ}
    (hp : Tracks p f) (ha : a.Contains b) : Tracks (scale a p) (fun x => b*f x) := by
  obtain ⟨q,hq,he⟩ := hp
  exact ⟨RadialPolynomial30.scale b q,contains_scale ha hq,
    fun x => by rw [RadialPolynomial30.eval_scale,he]⟩

theorem Tracks.congr {p : List Interval} {f g : ℝ → ℝ}
    (hp : Tracks p f) (h : ∀x,f x=g x) : Tracks p g := by
  obtain ⟨q,hq,he⟩ := hp
  exact ⟨q,hq,fun x => (he x).trans (h x)⟩

def neg (p : List Interval) : List Interval := scale (Interval.point (-1)) p
def sub (p q : List Interval) : List Interval := add p (neg q)

theorem Tracks.neg {p : List Interval} {f : ℝ → ℝ} (hp : Tracks p f) :
    Tracks (neg p) (fun x => -f x) := by
  have h := hp.scale (Interval.point_mem (-1))
  simpa only [Polynomial.neg,Rat.cast_neg,Rat.cast_one,neg_one_mul] using h

theorem Tracks.sub {p q : List Interval} {f g : ℝ → ℝ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (sub p q) (fun x => f x-g x) := by
  simpa only [Polynomial.sub,sub_eq_add_neg] using hp.add hq.neg

end Polynomial

inductive Expr (n : ℕ) where
  | variable : Expr n
  | atom : Fin n → Expr n
  | rational : ℚ → Expr n
  | add : Expr n → Expr n → Expr n
  | mul : Expr n → Expr n → Expr n
  | neg : Expr n → Expr n
  | pow : Expr n → ℕ → Expr n
  deriving Repr

namespace Expr
variable {n : ℕ}

def eval (v : Fin n → ℝ) (x : ℝ) : Expr n → ℝ
  | .variable => x
  | .atom i => v i
  | .rational q => q
  | .add a b => eval v x a+eval v x b
  | .mul a b => eval v x a*eval v x b
  | .neg a => -eval v x a
  | .pow a k => eval v x a^k

def coefficients (v : Fin n → Interval) : Expr n → List Interval
  | .variable => [Interval.point 0,Interval.point 1]
  | .atom i => [v i]
  | .rational q => [Interval.point q]
  | .add a b => Polynomial.add (coefficients v a) (coefficients v b)
  | .mul a b => Polynomial.mul (coefficients v a) (coefficients v b)
  | .neg a => Polynomial.neg (coefficients v a)
  | .pow a k => Polynomial.power (coefficients v a) k

theorem tracks (e : Expr n) {v : Fin n → Interval} {w : Fin n → ℝ}
    (hv : ∀i,(v i).Contains (w i)) :
    Polynomial.Tracks (coefficients v e) (fun x => eval w x e) := by
  induction e with
  | «variable» => exact Polynomial.Tracks.variable
  | atom i => exact Polynomial.Tracks.constant (hv i)
  | rational q => exact Polynomial.Tracks.constant (Interval.point_mem q)
  | add a b ha hb => exact ha.add hb
  | mul a b ha hb => exact ha.mul hb
  | neg a ha => exact ha.neg
  | pow a k ha => exact ha.power k

def check (v : Fin n → Interval) (e : Expr n) : Bool := positiveCheck (coefficients v e)

theorem check_sound (e : Expr n) {v : Fin n → Interval} {w : Fin n → ℝ}
    (hv : ∀i,(v i).Contains (w i)) (hc : e.check v=true) {x : ℝ} (hx : |x|≤1) :
    0<eval w x e := (e.tracks hv).positive hc hx

end Expr
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
