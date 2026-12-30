module

public import Strichartz.BasisCollisionDefs
import all Strichartz.BasisCollisionDefs

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Parseval for the collision complement

Within each finite block, the synthesis matrix is an isometry on its
columns. Subtracting the associated projection loses exactly the squared
norm of the column coefficients. Tensor Parseval and regrouping by total
degree then give the full norm formula without a truncation argument.
-/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite
open ProductL2 Finset

private theorem residual_real (a b : ℕ) (v : Index → ℝ) :
    ∑ i ∈ box a b, (v i - applyZ a b (adj a b v) i)^2 =
      (∑ i ∈ box a b, v i ^ 2) - ∑ r ∈ cols a b, adj a b v r ^ 2 := by
  have h : ∑ i ∈ box a b, v i * applyZ a b (adj a b v) i =
      ∑ r ∈ cols a b, adj a b v r ^ 2 := by
    rw [pairing]
    simp only [sq]
  simp only [sub_sq,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum,h,isometry]
  ring

theorem residual_norm (t : Index) (v : Index → ℂ) :
    ∑ i ∈ box t.1 t.2, ‖v i - removed t v i‖^2 =
      (∑ i ∈ box t.1 t.2, ‖v i‖^2) - projected t.1 t.2 v := by
  rcases t with ⟨a,b⟩
  let vr := fun i => (v i).re
  let vi := fun i => (v i).im
  simp only [removed,projected,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul,
    sum_add_distrib,← sq]
  change (∑ i ∈ box a b, (vr i - applyZ a b (adj a b vr) i)^2) +
      (∑ i ∈ box a b, (vi i - applyZ a b (adj a b vi) i)^2) =
    ((∑ i ∈ box a b, vr i ^ 2) + (∑ i ∈ box a b, vi i ^ 2)) -
      ((∑ r ∈ cols a b, adj a b vr r ^ 2) + (∑ r ∈ cols a b, adj a b vi r ^ 2))
  rw [residual_real,residual_real]
  ring

theorem pairCoeff_norm {e : Index → PlaneH} (he : Tight e) (F : PairH) :
    HasSum (fun t : Index => ∑ i ∈ box t.1 t.2, ‖pairCoeff e F t i‖^2) (‖F‖^2) := by
  refine (by_total (he.tensor_product he F)).congr_fun fun t => ?_
  exact sum_congr rfl fun i _ => by rw [pairCoeff,norm_inner_symm]

theorem collision_norm {e : Index → PlaneH} (he : Tight e) (F : PairH)
    (hc : ∀ t i, i ∈ box t.1 t.2 →
      pairCoeff e (Q F) t i = pairCoeff e F t i - removed t (pairCoeff e F t) i) :
    HasSum (fun t : Index => (∑ i ∈ box t.1 t.2, ‖pairCoeff e F t i‖^2) -
      projected t.1 t.2 (pairCoeff e F t)) (‖Q F‖^2) := by
  refine (pairCoeff_norm he (Q F)).congr_fun fun t => ?_
  rw [← residual_norm]
  exact sum_congr rfl fun i hi => by rw [hc t i hi]

end Strichartz.Free.Stability.Hermite
