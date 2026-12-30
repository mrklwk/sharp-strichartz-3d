module

public import Strichartz.ZonalReduce
import all Strichartz.ZonalReduce

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The remaining low-degree inequality as a test of a single
finite complex vector. The five cancellation equations in each real
component use the constant, the three coordinates, and the squared radius. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.PolynomialTest
open Tensor Zonal

theorem grid_size : Fintype.card grid = 28^3 := by
  rw [Fintype.card_coe]
  unfold grid
  rw [card_image_of_injective]
  · simp
  · rintro ⟨i,j,k⟩ ⟨l,m,n⟩ h
    have ha : (i.val:ℝ) = (l.val:ℝ) := congrArg (fun x : R3 => x.ofLp.1.ofLp.1) h
    have hb : (j.val:ℝ) = (m.val:ℝ) := congrArg (fun x : R3 => x.ofLp.1.ofLp.2) h
    have hc : (k.val:ℝ) = (n.val:ℝ) := congrArg (fun x : R3 => x.ofLp.2) h
    rw [show i = l from Fin.ext (Nat.cast_injective ha),
        show j = m from Fin.ext (Nat.cast_injective hb),
        show k = n from Fin.ext (Nat.cast_injective hc)]

theorem extendGrid_on (z : grid → ℂ) (x : grid) : extendGrid z x.val = z x := by
  rw [extendGrid,dif_pos x.property]

theorem extendGrid_off (z : grid → ℂ) {x : R3} (hx : x ∉ grid) : extendGrid z x = 0 := by
  rw [extendGrid,dif_neg hx]

def GridCancel (a : grid → ℝ) :=
  (∑ x, a x) = 0 ∧ (∀ i : Fin 3, ∑ x, a x * xyz x.val i = 0) ∧
    (∑ x, a x * ‖x.val‖^2) = 0

theorem grid_cancel_iff (a : R3 → ℝ) :
    GridCancel (fun x => a x.val) ↔ Cancel grid a := by
  constructor
  · rintro ⟨hz,hf,hr⟩
    refine ⟨?_,fun y => ?_,?_⟩
    · rw [← sum_coe_sort grid]
      exact hz
    · rw [← sum_coe_sort grid]
      simp only [← dot,mul_sum,← mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun i _ => by rw [← sum_mul,hf,zero_mul]
    · rw [← sum_coe_sort grid]
      exact hr
  · intro h
    refine ⟨?_,fun i => ?_,?_⟩
    · have hh := h.zero
      rw [← sum_coe_sort grid] at hh
      exact hh
    · have hh := h.first (axis i)
      rw [← sum_coe_sort grid] at hh
      simpa only [real_inner_comm (axis i),axis_dot] using hh
    · have hh := h.radial
      rw [← sum_coe_sort grid] at hh
      exact hh

theorem extend_cancel_iff (z : grid → ℂ) (f : ℂ → ℝ) :
    GridCancel (fun x => f (z x)) ↔ Cancel grid (fun x => f (extendGrid z x)) := by
  rw [← grid_cancel_iff]
  simp only [extendGrid_on]

def FiniteTest :=
  ∀ z : grid → ℂ, GridCancel (fun x => (z x).re) → GridCancel (fun x => (z x).im) →
    LowBound grid (extendGrid z) 27

theorem finite_iff_fixed : FiniteTest ↔ Fixed27 := by
  unfold FiniteTest Fixed27
  simp only [moments_iff,extend_cancel_iff]

theorem finite_iff_grid : FiniteTest ↔ Grid27 :=
  finite_iff_fixed.trans fixed_grid_iff.symm

theorem finite_iff_low : FiniteTest ↔ LowTests :=
  finite_iff_grid.trans lowTests_iff.symm

theorem finite_counterexample (h : ¬FiniteTest) :
    ∃ z : grid → ℂ, GridCancel (fun x => (z x).re) ∧ GridCancel (fun x => (z x).im) ∧
      (Cost.Data.bids.map (Cost.Bid.term
        (Cost.Data.vector (support 27) (raw grid (extendGrid z))))).sum <
        |cubic grid (extendGrid z) 27| := by
  unfold FiniteTest LowBound at h
  push Not at h
  exact h

end Strichartz.Free.Gauss.PolynomialTest
