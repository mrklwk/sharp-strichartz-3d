module

public import Strichartz.SphHeat
import all Strichartz.SphHeat
public import Strichartz.RatNodes
import all Strichartz.RatNodes

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The coefficients of the radial polynomials -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

def level (d : ℕ) : Finset Index :=
  (range (d/2+1)).image (fun n => (n,d-2*n))

theorem level_mem (d : ℕ) (a : Index) : a ∈ level d ↔ 2*a.1+a.2 = d := by
  rcases a with ⟨n,l⟩
  simp [level]
  omega

def radialQ (a : Index) (i : ℕ) : ℚ :=
  ((-1/4:ℚ)^(a.1-i) / ((a.1-i).factorial:ℚ)) * RatTest.scaleQ i a.2

def radialFn (a : Index) : ℝ → ℝ :=
  ∑ i ∈ range (a.1+1), (radialQ a i:ℝ) • (fun t : ℝ => t^(2*i+a.2))

def shellMode (a : Index) (x : R3) : Shell :=
  fun t => (radialFn a t * R x^a.1) • harmonic a.2 x

def momentQ (d : ℕ) : ℚ :=
  if d % 2 = 0 then (3/5:ℚ)^(d/2) * ((d+1).factorial:ℚ) / ((d/2).factorial:ℚ) else 0

def cubicQ (a b c : Index) : ℚ :=
  ∑ i ∈ range (a.1+1), ∑ j ∈ range (b.1+1), ∑ k ∈ range (c.1+1),
    radialQ a i * radialQ b j * radialQ c k * momentQ (2*i+a.2+(2*j+b.2)+(2*k+c.2))

def sphAtom (μ : SphereMean) (a b c : Index) (x y z : R3) :=
  (cubicQ a b c:ℝ) * (R x^a.1 * R y^b.1 * R z^c.1) *
    sphTriple μ a.2 b.2 c.2 x y z

end Strichartz.Free.Gauss.Zonal
