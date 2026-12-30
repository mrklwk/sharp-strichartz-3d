module

public import Strichartz.SixComplete
import all Strichartz.SixComplete
public import Strichartz.SixPush
import all Strichartz.SixPush
public import Strichartz.SixSlotMoment
import all Strichartz.SixSlotMoment
public import Strichartz.SixTailLaw
import all Strichartz.SixTailLaw

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Separating one slot from the total center

The center of the remaining n+1 particles mixes orthogonally with
the first slot. This leaves one relative plane and an independent tail
energy. For two particles the tail is identically zero. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Six

theorem tail_push (n : ℕ) :
    MeasurePreserving (fun y => coord ((n:ℝ)+1) ((stack n).moment y))
      (stack n).μ (V.prod (tailLaw n)) := by
  cases n with
  | zero =>
    change MeasurePreserving (fun x : Plane₂ => coord ((0:ℕ)+1:ℝ) (momentum x))
      V (V.prod (Measure.dirac (0:ℝ)))
    simp only [Nat.cast_zero,zero_add,coord_one]
    exact ⟨by fun_prop,(Measure.prod_dirac _).symm⟩
  | succ n =>
    rw [Nat.cast_succ,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    exact push n

def splitSlot (n : ℕ) (y : (stack n).more.α) : Plane₂ × Plane₂ × ℝ :=
  let t := coord ((n:ℝ)+1) ((stack n).moment y.2)
  let u := mix ((n:ℝ)+1) (y.1,t.1)
  (u.1,u.2,t.2)

private def splitMix (n : ℕ) (x : Plane₂ × Plane₂ × ℝ) : Plane₂ × Plane₂ × ℝ :=
  let u := mix ((n:ℝ)+1) (x.1,x.2.1)
  (u.1,u.2,x.2.2)

private theorem splitMix_preserving (n : ℕ) :
    MeasurePreserving (splitMix n) (V.prod (V.prod (tailLaw n))) (V.prod (V.prod (tailLaw n))) := by
  have ha := measurePreserving_prodAssoc V V (tailLaw n)
  have hr : MeasurePreserving (mix ((n:ℝ)+1)) (V.prod V) (V.prod V) :=
    rotate_preserving (mix_unit (by positivity))
  exact ha.comp ((hr.prod (MeasurePreserving.id (tailLaw n))).comp (MeasurePreserving.symm _ ha))

theorem split_preserving (n : ℕ) :
    MeasurePreserving (splitSlot n) (stack n).more.μ (V.prod (V.prod (tailLaw n))) := by
  have he : splitSlot n = splitMix n ∘ Prod.map id
      (fun x => coord ((n:ℝ)+1) ((stack n).moment x)) := rfl
  rw [he]
  exact (splitMix_preserving n).comp ((MeasurePreserving.id V).prod (tail_push n))

theorem split_coord (n : ℕ) (y : (stack n).more.α) :
    coord ((n:ℝ)+2) ((stack n).more.moment y) =
      ((splitSlot n y).1,‖(splitSlot n y).2.1‖^2/2 + (splitSlot n y).2.2) := by
  rw [show (n:ℝ)+2 = (n:ℝ)+1+1 by ring]
  exact update (by positivity : 0 < (n:ℝ)+1) y.1 ((stack n).moment y.2)

theorem split_moment (n : ℕ) (y : (stack n).more.α) :
    (stack n).more.moment y = combine ((n:ℝ)+2) (splitSlot n y).1
      (‖(splitSlot n y).2.1‖^2/2 + (splitSlot n y).2.2) := by
  have h := recover (by positivity : 0 < (n:ℝ)+2) ((stack n).more.moment y)
  rw [split_coord] at h
  exact h.symm

private theorem zeta_add (a b : Plane₂) : zeta (a+b) = zeta a + zeta b := by
  simp [zeta]
  ring

private theorem zeta_sub (a b : Plane₂) : zeta (a-b) = zeta a - zeta b := by
  simp [zeta]
  ring

private theorem zeta_smul (a : ℝ) (x : Plane₂) : zeta (a • x) = (a:ℂ)*zeta x := by
  simp [zeta]
  ring

private theorem zeta_rotate {a b : ℝ} (hu : a^2+b^2 = 1) (x : Plane₂ × Plane₂) :
    zeta x.1 = (a:ℂ) * zeta (rotate a b x).1 + (b:ℂ) * zeta (rotate a b x).2 := by
  have hv : (a:ℂ)^2+(b:ℂ)^2 = 1 := by exact_mod_cast hu
  simp only [rotate,zeta_add,zeta_sub,zeta_smul]
  linear_combination -zeta x.1 * hv

theorem split_zeta (n : ℕ) (y : (stack n).more.α) :
    zeta y.1 = zeta (splitSlot n y).1 / (↑√((n:ℝ)+2):ℂ) +
      (↑((√((n:ℝ)+2))⁻¹ * √((n:ℝ)+1)):ℂ)*zeta (splitSlot n y).2.1 := by
  rw [show (n:ℝ)+2 = (n:ℝ)+1+1 by ring,div_eq_inv_mul,← Complex.ofReal_inv]
  exact zeta_rotate (mix_unit (by positivity : 0 < (n:ℝ)+1))
    (y.1,(coord ((n:ℝ)+1) ((stack n).moment y.2)).1)

private theorem zeta_center (n : ℕ) (M : Phase) :
    zeta M.ofLp.1 / (↑(n+2:ℕ):ℂ) =
      zeta (coord ((n:ℝ)+2) M).1 / (↑√((n:ℝ)+2):ℂ) := by
  have he : (↑(n+2:ℕ):ℂ) = (↑√((n:ℝ)+2):ℂ)^2 := by
    rw [← Complex.ofReal_pow,sq_sqrt (by positivity)]
    push_cast
    rfl
  rw [he,coord]
  dsimp only
  rw [zeta_smul,Complex.ofReal_inv,div_eq_mul_inv,div_eq_mul_inv,← inv_pow]
  ring

theorem split_poly (n a b : ℕ) (y : (stack n).more.α) :
    slotPoly (n+2) a b ((stack n).more.moment y) = momentPoly (n+2) a b
      (zeta (splitSlot n y).1 / (↑√((n:ℝ)+2):ℂ))
      (‖(splitSlot n y).2.1‖^2/2 + (splitSlot n y).2.2) := by
  rw [slotPoly,zeta_center,Nat.cast_add,Nat.cast_ofNat,split_coord]

end Strichartz.Free.Stability.Six
