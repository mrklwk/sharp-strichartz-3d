module

public import Strichartz.ZonalGram
import all Strichartz.ZonalGram

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Normalization of the angular average -/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal

def sphWt (d : ℕ) : ℝ := (d.factorial:ℝ) / ((2*d+1).factorial:ℝ)

theorem sphWt_pos (d : ℕ) : 0 < sphWt d := by unfold sphWt; positivity

structure SphereMean where
  m : V →ₗ[ℝ] ℝ
  radial (k : ℕ) (f : V) : m (U k f) = m f
  power (d : ℕ) (x : R3) : m (P d x) =
    if d % 2 = 0 then (1/4:ℝ)^(d/2) / ((d+1).factorial:ℝ) * R x^(d/2) else 0

def sphTriple (μ : SphereMean) (a b c : ℕ) (x y z : R3) :=
  μ.m (harmonic a x * harmonic b y * harmonic c z)

end Strichartz.Free.Gauss.Zonal
