module

public import Strichartz.Finite31IntegerTables
import all Strichartz.Finite31IntegerTables
public import Lean.Elab.Term
import all Lean.Elab.Term

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Candidate-data elaboration emits ordinary constructor terms only. -/
namespace Strichartz.Bareiss.Finite31
open Lean Elab Term
private meta partial def integerTableExpr (xs : Array (ℕ × ℤ)) : Expr :=
  if xs.isEmpty then mkConst ``IntegerTable.empty else
  let m := xs.size/2
  let x := xs[m]!
  mkAppN (mkConst ``IntegerTable.node) #[mkNatLit x.1,mkIntLit x.2,
    integerTableExpr (xs.extract 0 m),integerTableExpr (xs.extract (m+1) xs.size)]
elab "integerTable31% " raw:str : term => do
  let mut xs : Array (ℕ × ℤ) := #[]
  for entry in raw.getString.splitOn ";" do
    if entry != "" then
      match entry.splitOn ":" with
      | [k,v] =>
        match k.toNat?,v.toInt? with
        | some k,some v => xs := xs.push (k,v)
        | _,_ => throwError "Invalid integer table entry"
      | _ => throwError "Expected key:value integer table entry"
  return integerTableExpr xs
private def exampleTable : IntegerTable := integerTable31% "0:7;1:-4;2:11"
example : exampleTable.get 1 = -4 := by decide +kernel
end Strichartz.Bareiss.Finite31
