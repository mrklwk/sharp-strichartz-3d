module

public import Strichartz.SixScalarBase
import all Strichartz.SixScalarBase
public import Strichartz.SixDisk
import all Strichartz.SixDisk

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Conditional scalar moment of the first slot

Both sides have the same total center variable. At almost every center,
the radial powers are integrable simultaneously and the relative disk
identity applies. -/
noncomputable section
open MeasureTheory Real
open scoped ComplexConjugate
namespace Strichartz.Free.Stability.Six

namespace Scalar

theorem conditional (n a b : ℕ) {f : Phase → ℂ} (hf : Measurable f)
    (hi : ∀ j, Integrable (power n j f) (V.prod (V.prod (tailLaw n))))
    (hL : Integrable (left n a b f) (V.prod (V.prod (tailLaw n))))
    (hR : Integrable (right n a b f) (V.prod (law n))) :
    (∫ x, left n a b f x ∂V.prod (V.prod (tailLaw n))) =
      ∫ z, right n a b f z ∂V.prod (law n) := by
  rw [integral_prod _ hL,integral_prod _ hR]
  have hh : ∀ᵐ x ∂V, ∀ j : ℕ, Integrable (fun t => power n j f (x,t)) (V.prod (tailLaw n)) :=
    ae_all_iff.mpr fun j => (hi j).prod_right_ae
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  have hm : Measurable (fun t => f (together n (x,t))) :=
    hf.comp ((together_cont n).measurable.comp measurable_prodMk_left)
  simp only [power,full,rel] at hx
  simpa only [left,right,pick,full,rel] using
    (disk_moment n a b (center n x) (scale n) (scale_sq n) hm hx)

end Scalar

theorem slot_integral (n a b : ℕ) {f : Phase → ℂ} (hf : Measurable f)
    (hi : ∀ j : ℕ, Integrable (fun y => (↑‖(splitSlot n y).2.1‖:ℂ)^j *
      f ((stack n).more.moment y)) (stack n).more.μ)
    (hL : Integrable (fun y : (stack n).more.α => (zeta y.1^a * conj (zeta y.1)^b) *
      f ((stack n).more.moment y)) (stack n).more.μ)
    (hR : Integrable (fun y => slotPoly (n+2) a b ((stack n).more.moment y) *
      f ((stack n).more.moment y)) (stack n).more.μ) :
    (∫ y : (stack n).more.α, (zeta y.1^a * conj (zeta y.1)^b) *
      f ((stack n).more.moment y) ∂(stack n).more.μ) =
    ∫ y, slotPoly (n+2) a b ((stack n).more.moment y) *
      f ((stack n).more.moment y) ∂(stack n).more.μ := by
  have hl := Scalar.transfer (split_preserving n) (Scalar.left_meas n a b hf)
    (Scalar.left_eq n a b f) hL
  have hr := Scalar.transfer (Scalar.summary_push n) (Scalar.right_meas n a b hf)
    (Scalar.right_eq n a b f) hR
  refine hl.2.trans ((Scalar.conditional n a b hf ?_ hl.1 hr.1).trans hr.2.symm)
  exact fun j => (Scalar.transfer (split_preserving n) (Scalar.power_meas n j hf)
    (Scalar.power_eq n j f) (hi j)).1

end Strichartz.Free.Stability.Six
