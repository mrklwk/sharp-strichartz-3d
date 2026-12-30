module

public import Strichartz.PacketNormalCoords
import all Strichartz.PacketNormalCoords

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Mixed third and fourth Gaussian moments by polarization -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Gauss.Frame

/-- Simultaneously keep the integrability assertion required by linearity. -/
def Moment (f : R3 → ℂ) (s : ℂ) : Prop := Integrable f ∧ (∫ x, f x) = s

namespace Moment
variable {f g : R3 → ℂ} {s t : ℂ}

theorem add (hf : Moment f s) (hg : Moment g t) :
    Moment (fun x => f x + g x) (s+t) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1,hf.2,hg.2]⟩

theorem sub (hf : Moment f s) (hg : Moment g t) :
    Moment (fun x => f x - g x) (s-t) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1,hf.2,hg.2]⟩

theorem mul (hf : Moment f s) (a : ℂ) :
    Moment (fun x => a * f x) (a*s) :=
  ⟨hf.1.const_mul a, by erw [integral_const_mul a f,hf.2]⟩

theorem sum {f : Ix → R3 → ℂ} {s : Ix → ℂ} (h : ∀ i, Moment (f i) (s i)) :
    Moment (fun x => ∑ i, f i x) (∑ i, s i) := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1),?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem convert (hf : Moment f s) (he : ∀ x, f x = g x) (hs : s = t) : Moment g t := by
  rwa [← funext he, ← hs]

end Moment

namespace Normal
variable {D : R3 → ℂ} {F : R3 → R3} {w L : ℂ} {r : R3}

theorem moment0 (h : Normal D F w L r) : Moment D w :=
  ⟨by simpa only [pow_zero,mul_one] using h.integ 0 0 (by decide),h.zero⟩

theorem moment1 (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * X u (F x)) (w*(L*X u r)) :=
  ⟨by simpa only [pow_one] using h.integ u 1 (by decide),h.one u⟩

theorem moment2 (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * X u (F x)^2) (w*((L*X u r)^2 + sq u)) :=
  ⟨h.integ u 2 (by decide),h.two u⟩

theorem moment3 (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * X u (F x)^3)
      (w*((L*X u r)^3 + 3*sq u*(L*X u r))) :=
  ⟨h.integ u 3 (by decide),h.three u⟩

theorem moment4 (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * X u (F x)^4)
      (w*((L*X u r)^4 + 6*sq u*(L*X u r)^2 + 3*(sq u)^2)) :=
  ⟨h.integ u 4 (by decide),h.four u⟩

theorem moment12 (h : Normal D F w L r) (u v : R3) :
    Moment (fun x => D x * (X u (F x) * X v (F x)^2))
      (w*(L^3*X u r * X v r^2 + L*(sq v*X u r + 2*X u v*X v r))) := by
  have hp := (((h.moment3 (u+v)).add (h.moment3 (u-v))).sub
    ((h.moment3 u).mul 2)).mul (1/6)
  refine hp.convert ?_ ?_
  · intro x
    rw [X_add,X_sub]
    ring
  · rw [X_add,X_sub,sq_add_X,sq_sub_X]
    ring

theorem moment22 (h : Normal D F w L r) (u v : R3) :
    Moment (fun x => D x * (X u (F x)^2 * X v (F x)^2))
      (w*(L^4*X u r^2 * X v r^2 +
        L^2*(sq u*X v r^2 + sq v*X u r^2 + 4*X u v*X u r*X v r) +
        sq u*sq v + 2*X u v^2)) := by
  have hp := (((h.moment4 (u+v)).add (h.moment4 (u-v))).sub
    (((h.moment4 u).add (h.moment4 v)).mul 2)).mul (1/12)
  refine hp.convert ?_ ?_
  · intro x
    rw [X_add,X_sub]
    ring
  · rw [X_add,X_sub,sq_add_X,sq_sub_X]
    ring

end Normal
end Strichartz.Free.Gauss.Frame
