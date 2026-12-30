module

public meta import Lean.Elab.Term.TermElabM
public import Lean.Elab.Term
import all Lean.Elab.Term
public import Lean.Elab.Tactic.Decide
import all Lean.Elab.Tactic.Decide
public import Init.Data.Fin.Lemmas
import all Init.Data.Fin.Lemmas

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pure integer data and arithmetic. This module imports no Mathlib. -/
namespace Strichartz.Core64

def decideAllFin (n : Nat) (p : Fin n → Prop) (d : ∀ i, Decidable (p i)) :
    Decidable (∀ i, p i) :=
  match n with
  | 0 => .isTrue (fun i => False.elim (Nat.not_lt_zero i.val i.isLt))
  | n+1 =>
    match d 0 with
    | .isFalse h => .isFalse (fun all => h (all 0))
    | .isTrue h =>
      match decideAllFin n (fun i => p i.succ) (fun i => d i.succ) with
      | .isFalse h' => .isFalse (fun all => h' (fun i => all i.succ))
      | .isTrue h' => .isTrue (Fin.cases h h')

instance (n : Nat) (p : Fin n → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
  decideAllFin n p inferInstance

instance (m n : Nat) (p : Fin m × Fin n → Prop) [DecidablePred p] :
    Decidable (∀ i, p i) :=
  match decideAllFin m (fun i => ∀ j, p (i,j))
      (fun i => decideAllFin n (fun j => p (i,j)) (fun j => inferInstance)) with
  | .isFalse h => .isFalse (fun all => h (fun i j => all (i,j)))
  | .isTrue h => .isTrue (fun i => h i.1 i.2)

inductive IntegerTable where
  | empty
  | node (key : Nat) (value : Int) (lower upper : IntegerTable)

def IntegerTable.get : IntegerTable → Nat → Int
  | .empty, _ => 0
  | .node k v l r, i => if i=k then v else if i<k then l.get i else r.get i

structure PackedTable where
  data : IntegerTable
  bits : Nat

def PackedTable.get (t : PackedTable) (i : Nat) : Int :=
  let z := ((t.data.get (i/16)).toNat >>> ((i%16)*t.bits)) % 2^t.bits
  if z%2=0 then Int.ofNat (z/2) else Int.negSucc (z/2)

def total (n : Nat) (f : Nat → Int) : Int := Nat.rec 0 (fun i acc => acc+f i) n

def integerOp (a b : Nat) (v : Nat → Nat → Int) (i j : Nat) : Int :=
  (i:Int)*v (i-1) j + ((a-i:Nat):Int)*v (i+1) j -
    ((j:Int)*v i (j-1) + ((b-j:Nat):Int)*v i (j+1)) -
    ((a:Int)-b)*v i j

open Lean Elab Term
private meta partial def integerTableExpr (xs : Array (Nat × Int)) : Expr :=
  if xs.isEmpty then mkConst ``IntegerTable.empty else
  let m := xs.size/2
  let x := xs[m]!
  mkAppN (mkConst ``IntegerTable.node) #[mkNatLit x.1,mkIntLit x.2,
    integerTableExpr (xs.extract 0 m),integerTableExpr (xs.extract (m+1) xs.size)]

elab "integerTable64% " raw:str : term => do
  let mut xs : Array (Nat × Int) := #[]
  for entry in raw.getString.splitOn ";" do
    if entry != "" then
      match entry.splitOn ":" with
      | [k,v] =>
        match k.toNat?,v.toInt? with
        | some k,some v => xs := xs.push (k,v)
        | _,_ => throwError "Invalid integer table entry"
      | _ => throwError "Expected key:value integer table entry"
  return integerTableExpr xs

end Strichartz.Core64
