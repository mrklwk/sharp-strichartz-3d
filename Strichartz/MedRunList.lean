module

public import Strichartz.MedEngine
import all Strichartz.MedEngine

import all Init.Data.Nat.Fold

@[expose] public section

/-! The ordered list of blocks in the two remaining strips. -/
namespace Strichartz.Med

def limit (L n : Nat) := if n < L then 7 else 4

def strip (L n : Nat) : List (Nat × Nat) :=
  ((List.range (n/2+1)).filter fun b => decide ((n-b-b)^2 < limit L n * n)).map
    (fun b => (n-b,b))

def blocks (L : Nat) :=
  ((List.range (2*L)).filter fun n => decide (15 ≤ n)).flatMap (strip L)

def allBlocks (u : Bin) (r : Data) :=
  (blocks r.L).all fun q => central u r q.1 q.2

end Strichartz.Med
