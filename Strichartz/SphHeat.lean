module

public import Strichartz.SphBase
import all Strichartz.SphBase

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Finite polynomial generating functions in the radial variable -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal
abbrev Shell := ℝ → V
def packet (d : ℕ) (x : R3) (s : ℝ) : Shell :=
  ∑ j ∈ range (d/2+1), ((-s/4)^j / (j.factorial:ℝ)) •
    (fun t : ℝ => t^(d-2*j) • P (d-2*j) x)

def radMoment (d : ℕ) : ℝ :=
  if d % 2 = 0 then (3/5:ℝ)^(d/2) * ((d+1).factorial:ℝ) / ((d/2).factorial:ℝ) else 0

structure RadialMean where
  m : (ℝ → ℝ) →ₗ[ℝ] ℝ
  power (d : ℕ) : m (fun t => t^d) = radMoment d

def expectation (μ : SphereMean) (ν : RadialMean) : Shell →ₗ[ℝ] ℝ where
  toFun f := ν.m (fun t => μ.m (f t))
  map_add' f g := by simp only [Pi.add_apply,map_add]; exact map_add ν.m _ _
  map_smul' r f := by simp only [Pi.smul_apply,map_smul,RingHom.id_apply]; exact map_smul ν.m _ _

end Strichartz.Free.Gauss.Zonal
