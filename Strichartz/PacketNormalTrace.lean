module

public import Strichartz.PacketNormalPolar
import all Strichartz.PacketNormalPolar

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Tracing the polarized moments in three coordinates -/
noncomputable section
open MeasureTheory
namespace Strichartz.Free.Gauss.Frame.Normal

variable {D : R3 → ℂ} {F : R3 → R3} {w L : ℂ} {r : R3}

theorem momentSq (h : Normal D F w L r) :
    Moment (fun x => D x * sq (F x)) (w*(L^2*sq r+3)) := by
  have hs := Moment.sum fun i => h.moment2 (e i)
  refine hs.convert ?_ ?_
  · intro x
    rw [← Finset.mul_sum,sum_X_sq]
  · simp only [sq_e, ← sum_X_sq r, Ix, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring

theorem moment1Sq (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * (X u (F x) * sq (F x)))
      (w * (L*X u r) * (L^2*sq r+5)) := by
  have hs := Moment.sum fun i => h.moment12 u (e i)
  refine hs.convert ?_ ?_
  · intro x
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_X_sq]
  · have hsym (i : Ix) : X u (e i) = X (e i) u := X_symm _ _
    simp only [sq_e, hsym, ← sum_X_sq r, ← sum_X_mul u r, Ix,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring

theorem moment2Sq (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * (X u (F x)^2 * sq (F x)))
      (w * (L^4*X u r^2*sq r + L^2*(sq u*sq r+7*X u r^2)+5*sq u)) := by
  have hs := Moment.sum fun i => h.moment22 u (e i)
  refine hs.convert ?_ ?_
  · intro x
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_X_sq]
  · have hsym (i : Ix) : X u (e i) = X (e i) u := X_symm _ _
    simp only [sq_e, hsym, ← sum_X_sq r, ← sum_X_sq u, ← sum_X_mul u r, Ix,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring

theorem momentSqSq (h : Normal D F w L r) :
    Moment (fun x => D x * (sq (F x) * sq (F x)))
      (w * (L^4*(sq r)^2 + 10*L^2*sq r + 15)) := by
  have hs := Moment.sum fun i => h.moment2Sq (e i)
  refine hs.convert ?_ ?_
  · intro x
    rw [← Finset.mul_sum,← Finset.sum_mul,sum_X_sq]
  · simp only [sq_e, ← sum_X_sq r, Ix, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    ring

theorem momentCross (h : Normal D F w L r) (u : R3) :
    Moment (fun x => D x * (X u (F x) * R (F x))) (w * (L*X u r) * (L^2 * sq r + 2)) := by
  refine ((h.moment1Sq u).sub ((h.moment1 u).mul 3)).convert ?_ ?_
  · intro x
    unfold R
    ring
  · ring

theorem cross_integrable (h : Normal D F w L r) (u : R3) :
    Integrable (fun x => D x * (X u (F x) * R (F x))) :=
  (h.momentCross u).1

theorem cross (h : Normal D F w L r) (u : R3) :
    (∫ x, D x * (X u (F x) * R (F x))) = w * (L*X u r) * (L^2 * sq r + 2) :=
  (h.momentCross u).2

theorem momentRadial (h : Normal D F w L r) :
    Moment (fun x => D x * (R (F x) * R (F x))) (w * (L^4*(sq r)^2 + 4*L^2*sq r+6)) := by
  refine ((h.momentSqSq.sub (h.momentSq.mul 6)).add (h.moment0.mul 9)).convert ?_ ?_
  · intro x
    unfold R
    ring
  · ring

theorem radial_integrable (h : Normal D F w L r) :
    Integrable (fun x => D x * (R (F x) * R (F x))) :=
  h.momentRadial.1

theorem radial (h : Normal D F w L r) :
    (∫ x, D x * (R (F x) * R (F x))) = w * (L^4*(sq r)^2 + 4*L^2*sq r+6) :=
  h.momentRadial.2

end Strichartz.Free.Gauss.Frame.Normal
