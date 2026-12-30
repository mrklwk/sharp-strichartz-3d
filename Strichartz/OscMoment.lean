module

public import Strichartz.OscTimePhase
import all Strichartz.OscTimePhase
public import Strichartz.BasisIntegrals
import all Strichartz.BasisIntegrals

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Mixed form after integrating in space at a fixed time. -/
noncomputable section
open MeasureTheory Finset Real
open scoped ComplexConjugate
namespace Strichartz.Free.Gauss.Signed
open OscTime Projection.Schur

def mixedEntry (a : ℂ) (D : Hermites.Index → Block) (T S : Hermites.Index)
    (i j : ℕ) (t : ℝ) : ℂ :=
  if T.2 = S.2 then
    (μ a t : ℂ) * (ρ a t ^ S.1 * conj (ρ a t) ^ T.1) *
      ((D T).a i * conj ((D S).a j) * (↑(√(b (T.1-i) * b (S.1-j)) * V Projection.Schur.q T.2.1 i j) : ℂ))
  else 0

def mixedTime (a : ℂ) (D : Hermites.Index → Block) (N : ℕ) (t : ℝ) : ℂ :=
  ∑ T ∈ blockBox N, ∑ i ∈ range (T.1+1),
    ∑ S ∈ blockBox N, ∑ j ∈ range (S.1+1), mixedEntry a D T S i j t

end Strichartz.Free.Gauss.Signed
