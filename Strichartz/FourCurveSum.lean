module

public import Strichartz.FourCurve
import all Strichartz.FourCurve
public import Strichartz.FourRotate
import all Strichartz.FourRotate
public import Strichartz.FourBlockLowSum
import all Strichartz.FourBlockLowSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The collision deficit on a plane input in the Cartesian coordinates
of an arbitrary shifted line basis, repeated on the two factors. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability.Hermite.Four
open Gauss.Signed Gauss.Line.Fock ProductL2

theorem actual_sum {a : ℂ} (ha : 0 < a.re) (c : ℂ) (v : PlaneH) :
    let e := Gauss.Line.Fock.Basis.shifted ha c
    let g := fun i : Index => ⟪Cube.separatedInput (e i.1) (e i.2),v⟫_ℂ
    HasSum (comp (turn g)) (Stability.D v) := by
  let hp := (unit_width ha c).pair (unit_width ha c)
  let w : Coordinates hp := ⟨c,c,1,norm_one,by rw [one_smul]⟩
  let e := Basis.shifted ha c
  let g := fun i : Index => ⟪Cube.separatedInput (e i.1) (e i.2),v⟫_ℂ
  have he (i : Index) : w.basis i = Cube.separatedInput (e i.1) (e i.2) := by
    simp only [w,Coordinates.basis,cartesian,one_smul,e]
  have h (t : Index) : pairCoeff w.polar (tensor v v) t =
      square (turn g) t.1 t.2 := by
    funext i
    simp only [pairCoeff,inner_tensor,turn_eq,he,square,g]
  have hs := collision_norm w.polar_tight (tensor v v) (fun t i hi =>
    projection_coeff (tensor v v) t i hi (w.column_projection t))
  refine hs.congr_fun fun t => ?_
  rw [h t]
  rfl

end Strichartz.Free.Stability.Hermite.Four
