module

public import Strichartz.SixCoordinates
import all Strichartz.SixCoordinates
public import Strichartz.SixEnergy
import all Strichartz.SixEnergy

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Joint law of the center and relative energy

After mixing the new plane with the previous center, one component is
the new center. The half squared norm of the other augments the old
relative energy independently of the center. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Stability.Six

private theorem push_pair :
    MeasurePreserving (fun z : Plane₂ × Plane₂ =>
      coord 2 (momentum z.1 + momentum z.2)) (V.prod V) (V.prod (law 0)) := by
  have h : MeasurePreserving (mix 1) (V.prod V) (V.prod V) :=
    rotate_preserving (mix_unit one_pos)
  have he : (fun z : Plane₂ × Plane₂ => coord 2 (momentum z.1 + momentum z.2)) =
      Prod.map id (fun t : Plane₂ => ‖t‖^2/2) ∘ mix 1 := by
    funext z
    rw [show (2:ℝ) = 1+1 by norm_num,update one_pos,coord_one,add_zero,one_add_one_eq_two]
    rfl
  rw [he]
  exact ((MeasurePreserving.id V).prod energy_base).comp h

private theorem push_more {k : ℝ} (hk : 0 < k) (p : Pack) (n : ℕ)
    (h : MeasurePreserving (fun x => coord k (p.moment x)) p.μ (V.prod (law n))) :
    MeasurePreserving (fun x => coord (k+1) (p.more.moment x)) p.more.μ (V.prod (law (n+1))) := by
  have ha := measurePreserving_prodAssoc V V (law n)
  have hr : MeasurePreserving (mix k) (V.prod V) (V.prod V) :=
    rotate_preserving (mix_unit hk)
  have hm := ha.comp ((hr.prod (MeasurePreserving.id (law n))).comp (MeasurePreserving.symm _ ha))
  have hu := ((MeasurePreserving.id V).prod (energy_step n)).comp
    (hm.comp ((MeasurePreserving.id V).prod h))
  change MeasurePreserving
    (fun x : Plane₂ × p.α => coord (k+1) (momentum x.1 + p.moment x.2))
    (V.prod p.μ) (V.prod (law (n+1)))
  simp only [update hk]
  exact hu

theorem push (n : ℕ) :
    MeasurePreserving (fun x => coord ((n:ℝ)+2) ((stack (n+1)).moment x))
      (stack (n+1)).μ (V.prod (law n)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_add (2:ℝ)]
    exact push_pair
  | succ n ih =>
    rw [Nat.cast_succ,show (n:ℝ)+1+2 = (n:ℝ)+2+1 by ring]
    exact push_more (by positivity : 0 < (n:ℝ)+2) (stack (n+1)) n ih

end Strichartz.Free.Stability.Six
