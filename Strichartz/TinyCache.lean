module

public import Strichartz.MedBareiss
import all Strichartz.MedBareiss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Cached evaluation of exact elimination. The cache changes neither
the matrix nor the Boolean result. It can use an arbitrary list of
indices, as a miss evaluates the original entry. -/
namespace Strichartz.Bareiss
open Free.Gauss.RatTest Finset

variable {X Y : Type} [DecidableEq X]

structure Saved (X Y : Type) where
  get : X → X → Y

@[noinline] def save (xs : List X) (K : X → X → Y) : Saved X Y :=
  let rows := xs.map fun x => xs.map (K x)
  ⟨fun x y =>
    match rows[xs.idxOf x]? with
    | none => K x y
    | some r =>
      match r[xs.idxOf y]? with
      | none => K x y
      | some z => z⟩

theorem save_eq (xs : List X) (K : X → X → Y) : (save xs K).get = K := by
  have e (x : X) (h : x ∉ xs) : xs[xs.idxOf x]? = none :=
    List.getElem?_eq_none (le_of_not_gt (mt List.idxOf_lt_length_iff.mp h))
  funext x y
  by_cases hx : x ∈ xs
  · by_cases hy : y ∈ xs
    · simp [save,List.getElem?_idxOf hx,List.getElem?_idxOf hy]
    · simp [save,List.getElem?_idxOf hx,e y hy]
  · simp [save,e x hx]

variable [Fintype X]

@[noinline] def divisor (M N : Saved X ℤ) (p : X) (d : ℤ) : Bool :=
  decide (∀ i j, d * N.get i j = M.get p p * M.get i j - M.get i p * M.get j p)

@[noinline] def cachedRun (xs : List X) (M : Saved X ℤ) (d : ℤ) : List X → Bool
  | [] => decide (∀ i j, M.get i j = 0)
  | p::ps => if 0 < M.get p p then
    let N := save xs (change M.get p d)
    divisor M N p d && cachedRun xs N (M.get p p) ps
    else cachedRun xs M d ps

theorem cachedRun_eq (xs : List X) (M : Saved X ℤ) (d : ℤ) (ps : List X) :
    cachedRun xs M d ps = run M.get d ps := by
  induction ps generalizing M d with
  | nil => rfl
  | cons p ps ih => simp only [cachedRun,run,divisor,save_eq,ih]

@[noinline] def startRun (ps : List X) (A : Saved X ℚ) (c : ℕ) (M : Saved X ℤ) : Bool :=
  decide (0 < (c:ℤ) ∧ ∀ i j, lift M.get 1 c i j = A.get i j) &&
    cachedRun ps M 1 ps

@[noinline] def startQ (ps : List X) (A : Saved X ℚ) : Bool :=
  let c := common A.get
  startRun ps A c (save ps (clear A.get c))

def cachedQ (ps : List X) (K : Mat X) : Bool :=
  startQ ps (save ps K)

theorem cachedQ_eq (ps : List X) (K : Mat X) : cachedQ ps K = checkQ ps K := by
  simp only [cachedQ,startQ,startRun,checkQ,save_eq,cachedRun_eq]

end Strichartz.Bareiss
