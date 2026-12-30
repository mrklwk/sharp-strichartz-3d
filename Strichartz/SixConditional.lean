module

public import Strichartz.SixScalar
import all Strichartz.SixScalar
public import Strichartz.SixCut
import all Strichartz.SixCut

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The slot identity against an arbitrary square-integrable function
of the outer slot and the tail invariants. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six

theorem Pack.swap_cut (p : Pack) (x : p.more.more.Space) (c : Phase) (a b : ℕ)
    {S : Set Phase} (hs : MeasurableSet S) :
    Integrable (fun z => power a b z.2.1 * p.more.cut x c S z) p.more.more.μ := by
  have hm := hs.preimage p.more.more.measurable
  refine ((p.swap_weight_integrable x c a b).indicator hm).congr ?_
  exact .of_forall fun z => by
    by_cases hz : p.more.more.moment z ∈ S <;> simp [Pack.cut,hz]

theorem conditional_swap (n a b : ℕ) (x : (stack n).more.more.Space)
    (hx : x ∈ hull (stack n).more.slots) (c : Phase)
    {S : Set Phase} (hs : MeasurableSet S) {R : ℝ} (hr : ∀ M ∈ S, energy M ≤ R) :
    (∫ z, power a b z.2.1 * (stack n).more.cut x c S z ∂(stack n).more.more.μ) =
      ∫ z, slotPoly (n+2) a b ((stack n).more.moment z.2) *
        (stack n).more.cut x c S z ∂(stack n).more.more.μ := by
  obtain ⟨f,hf,he⟩ := (stack n).more.cut_form hx c hs
  have hl := (stack n).swap_cut x c a b hs
  have hpoly := poly_cut n a b x c hs hr
  have hh (j) := (split_cut n x c hs hr j).prod_right_ae
  rw [integral_prod _ hl,integral_prod _ hpoly]
  refine integral_congr_ae ?_
  filter_upwards [hl.prod_right_ae,hpoly.prod_right_ae,ae_all_iff.mpr hh,
    Measure.ae_ae_of_ae_prod he] with t hL hR hi h
  have eq (r : (stack n).more.α → ℂ) :
      (fun y => r y * (stack n).more.cut x c S (t,y)) =ᵐ[(stack n).more.μ]
        fun y => r y * f (t,(stack n).more.moment y) :=
    h.mono fun y hy => congrArg (r y * ·) hy
  refine (integral_congr_ae (eq (fun y => power a b y.1))).trans ?_
  refine Eq.trans ?_ (integral_congr_ae
    (eq (fun y => slotPoly (n+2) a b ((stack n).more.moment y)))).symm
  exact slot_integral n a b (f := fun M => f (t,M)) (hf.comp measurable_prodMk_left)
    (fun j => (hi j).congr (eq _)) (hL.congr (eq _)) (hR.congr (eq _))

end Strichartz.Free.Stability.Six
