module

public import Strichartz.SpectralNextTwoAngularLimit
import all Strichartz.SpectralNextTwoAngularLimit
public import Strichartz.ReplaceNearest
import all Strichartz.ReplaceNearest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Explicit centered unit-width Gaussian coordinates, so the finite
angular theorem requires no assumed coordinate witness. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.SpectralNextPlaneLimit
open Free Free.Gauss Free.Gauss.Line.Fock Signed

def standardPlane : PlaneH := Cube.separatedInput
  (unitPacket (show (0:ℝ)<(1:ℂ).re by norm_num) 0)
  (unitPacket (show (0:ℝ)<(1:ℂ).re by norm_num) 0)

theorem standard_width : Width (1:ℂ) standardPlane :=
  (unit_width (show (0:ℝ)<(1:ℂ).re by norm_num) 0).pair
    (unit_width (show (0:ℝ)<(1:ℂ).re by norm_num) 0)

def standardCoordinates : Coordinates standard_width where
  c := 0
  d := 0
  phase := 1
  norm := norm_one
  ground := by simp only [standardPlane,one_smul]

@[simp] theorem standard_coordinates_c : standardCoordinates.c=0 := rfl
@[simp] theorem standard_coordinates_d : standardCoordinates.d=0 := rfl

end Strichartz.SpectralNextPlaneLimit
