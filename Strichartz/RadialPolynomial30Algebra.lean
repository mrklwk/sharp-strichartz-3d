module

public import Strichartz.RadialPolynomial30Interval
import all Strichartz.RadialPolynomial30Interval

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Polynomial arithmetic for the interval certificates, with its
evaluation identities proved once over the reals. -/
noncomputable section
namespace Strichartz.ArcBounds.RadialPolynomial30

def add : List ℝ → List ℝ → List ℝ
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a+b)::add p q

def scale (a : ℝ) : List ℝ → List ℝ
  | [] => []
  | b::q => (a*b)::scale a q

def mul : List ℝ → List ℝ → List ℝ
  | [],_ => []
  | a::p,q => add (scale a q) (0::mul p q)

def power (p : List ℝ) : ℕ → List ℝ
  | 0 => [1]
  | n+1 => mul (power p n) p

theorem eval_add (p q : List ℝ) (x : ℝ) : eval (add p q) x=eval p x+eval q x := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,ih]; ring

theorem eval_scale (a : ℝ) (p : List ℝ) (x : ℝ) : eval (scale a p) x=a*eval p x := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => simp only [scale,eval,ih]; ring

theorem eval_mul (p q : List ℝ) (x : ℝ) : eval (mul p q) x=eval p x*eval q x := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => simp only [mul,eval_add,eval_scale,eval,ih]; ring

theorem eval_power (p : List ℝ) (n : ℕ) (x : ℝ) : eval (power p n) x=eval p x^n := by
  induction n with
  | zero => simp [power,eval]
  | succ n ih => simp only [power,eval_mul,ih,pow_succ]

end Strichartz.ArcBounds.RadialPolynomial30
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
namespace Polynomial
open Strichartz.ArcBounds

def add : List Interval → List Interval → List Interval
  | [],q => q
  | p,[] => p
  | a::p,b::q => (a.add b)::add p q

def scale (a : Interval) : List Interval → List Interval
  | [] => []
  | b::q => (a.mul b)::scale a q

def mul : List Interval → List Interval → List Interval
  | [],_ => []
  | a::p,q => add (scale a q) (Interval.point 0::mul p q)

def power (p : List Interval) : ℕ → List Interval
  | 0 => [Interval.point 1]
  | n+1 => mul (power p n) p

def Tracks (p : List Interval) (f : ℝ → ℝ) : Prop :=
  ∃q : List ℝ,List.Forall₂ Interval.Contains p q ∧ ∀x,RadialPolynomial30.eval q x=f x

theorem contains_add {p q : List Interval} {a b : List ℝ}
    (hp : List.Forall₂ Interval.Contains p a) (hq : List.Forall₂ Interval.Contains q b) :
    List.Forall₂ Interval.Contains (add p q) (RadialPolynomial30.add a b) := by
  induction hp generalizing q b with
  | nil => simpa only [add,RadialPolynomial30.add] using hq
  | @cons p₀ a₀ p a h₀ hp ih =>
    cases hq with
    | nil => simpa only [add,RadialPolynomial30.add] using List.Forall₂.cons h₀ hp
    | @cons q₀ b₀ q b h₁ hq => exact List.Forall₂.cons (h₀.add h₁) (ih hq)

theorem contains_scale {p : List Interval} {q : List ℝ} {a : Interval} {b : ℝ}
    (ha : a.Contains b) (hp : List.Forall₂ Interval.Contains p q) :
    List.Forall₂ Interval.Contains (scale a p) (RadialPolynomial30.scale b q) := by
  induction hp with
  | nil => exact .nil
  | cons h₀ hp ih => exact List.Forall₂.cons (ha.mul h₀) ih

theorem contains_mul {p q : List Interval} {a b : List ℝ}
    (hp : List.Forall₂ Interval.Contains p a) (hq : List.Forall₂ Interval.Contains q b) :
    List.Forall₂ Interval.Contains (mul p q) (RadialPolynomial30.mul a b) := by
  induction hp with
  | nil => exact .nil
  | cons h₀ hp ih =>
    exact contains_add (contains_scale h₀ hq)
      (List.Forall₂.cons (by simpa using Interval.point_mem 0) ih)

theorem contains_power {p : List Interval} {q : List ℝ}
    (hp : List.Forall₂ Interval.Contains p q) (n : ℕ) :
    List.Forall₂ Interval.Contains (power p n) (RadialPolynomial30.power q n) := by
  induction n with
  | zero => exact List.Forall₂.cons (by simpa using Interval.point_mem 1) .nil
  | succ n ih => exact contains_mul ih hp

theorem Tracks.constant {a : Interval} {b : ℝ} (h : a.Contains b) :
    Tracks [a] (fun _ => b) :=
  ⟨[b],List.Forall₂.cons h .nil,fun x => by simp [RadialPolynomial30.eval]⟩

theorem Tracks.variable : Tracks [Interval.point 0,Interval.point 1] id := by
  refine ⟨[0,1],?_,?_⟩
  · exact List.Forall₂.cons (by simpa using Interval.point_mem 0)
      (List.Forall₂.cons (by simpa using Interval.point_mem 1) .nil)
  · intro x; simp [RadialPolynomial30.eval]

theorem Tracks.add {p q : List Interval} {f g : ℝ → ℝ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (add p q) (fun x => f x+g x) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hf⟩ := hq
  exact ⟨RadialPolynomial30.add a b,contains_add ha hb,
    fun x => by rw [RadialPolynomial30.eval_add,he,hf]⟩

theorem Tracks.mul {p q : List Interval} {f g : ℝ → ℝ} (hp : Tracks p f) (hq : Tracks q g) :
    Tracks (mul p q) (fun x => f x*g x) := by
  obtain ⟨a,ha,he⟩ := hp
  obtain ⟨b,hb,hf⟩ := hq
  exact ⟨RadialPolynomial30.mul a b,contains_mul ha hb,
    fun x => by rw [RadialPolynomial30.eval_mul,he,hf]⟩

theorem Tracks.power {p : List Interval} {f : ℝ → ℝ} (hp : Tracks p f) (n : ℕ) :
    Tracks (power p n) (fun x => f x^n) := by
  obtain ⟨a,ha,he⟩ := hp
  exact ⟨RadialPolynomial30.power a n,contains_power ha n,
    fun x => by rw [RadialPolynomial30.eval_power,he]⟩

theorem Tracks.positive {p : List Interval} {f : ℝ → ℝ}
    (hp : Tracks p f) (hc : positiveCheck p=true) {x : ℝ} (hx : |x|≤1) : 0<f x := by
  obtain ⟨a,ha,he⟩ := hp
  rw [←he]
  exact positiveCheck_sound ha hc hx

end Polynomial
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
