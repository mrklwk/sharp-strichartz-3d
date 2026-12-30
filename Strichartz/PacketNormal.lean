module

public import Strichartz.PacketCancel
import all Strichartz.PacketCancel
public import Strichartz.SharpGaussModel
import all Strichartz.SharpGaussModel

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Frame

abbrev Ix := Fin 3
def e : Ix → R3 := ![coord ((1,0),0),coord ((0,1),0),coord ((0,0),1)]
def X (u y : R3) : ℂ := ↑⟪u,y⟫_ℝ
def sq (y : R3) : ℂ := (↑‖y‖:ℂ)^2
def R (y : R3) := sq y - 3
def Phi (F : R3 → R3) : Option Ix → R3 → ℂ
  | none => fun x => R (F x) / ↑(√6 : ℝ)
  | some i => fun x => X (e i) (F x)

structure Normal (D : R3 → ℂ) (F : R3 → R3) (w L : ℂ) (r : R3) : Prop where
  integ : ∀ (u : R3) (k : ℕ), k ≤ 4 → Integrable (fun x => D x * X u (F x)^k)
  zero : (∫ x, D x) = w
  one : ∀ u, (∫ x, D x * X u (F x)) = w * (L*X u r)
  two : ∀ u, (∫ x, D x * X u (F x)^2) = w * ((L*X u r)^2 + sq u)
  three : ∀ u, (∫ x, D x * X u (F x)^3) = w * ((L*X u r)^3 + 3*sq u*(L*X u r))
  four : ∀ u, (∫ x, D x * X u (F x)^4) =
    w * ((L*X u r)^4 + 6*sq u*(L*X u r)^2 + 3*(sq u)^2)

def scale (b : ℝ) := √2 * ‖PacketCancel.beta b‖
def field (a b : ℝ) (q x : R3) := scale b • (a • x + q)
def coeff (b : ℝ) : ℂ := -(↑(scale b):ℂ)/(2*PacketCancel.beta b)
def pair (v g : H) (x : R3) := ⟪v x,g x⟫_ℂ

end Strichartz.Free.Gauss.Frame
