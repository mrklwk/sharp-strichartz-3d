module

public import Strichartz.SphSum
import all Strichartz.SphSum
public import Strichartz.CostData
import all Strichartz.CostData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Ordered mode triples and the records of the finite certificate -/
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

def band (d : ℕ) : Band :=
  ((List.range (d/2+1)).reverse.map fun n => (n,d-2*n)).filter fun p =>
    decide (2 ≤ 2*p.1+p.2 ∧ (p.1 ≠ 1 ∨ p.2 ≠ 0))

def orderBands (d i : ℕ) : List Band :=
  if d < 16 then (band i).map fun a => [a] else if i < 2 then [] else [band i]

def slot (a b c : Index) : Bool :=
  decide (a.2 ≤ b.2+c.2 ∧ b.2 ≤ a.2+c.2 ∧ c.2 ≤ a.2+b.2) &&
    ! ([(1,3,1,6,2,9),(1,3,0,8,2,9),(2,2,0,6,3,6),
      (1,6,1,3,2,9),(0,8,1,3,2,9),(0,6,2,2,3,6)].contains
        (a.1,a.2,b.1,b.2,c.1,c.2))

def keep : Triple → Bool
  | ([a],[b],[c]) => slot a b c
  | _ => true

def ordered (d : ℕ) := ((List.range (d+1)).flatMap fun i =>
  (orderBands d i).flatMap fun A => (orderBands d (d-i)).flatMap fun B =>
    (orderBands d d).map fun C => (A,B,C)).filter keep

def decode (i : ℕ) : Band :=
  let a := Cost.Data.atKey (i%100)
  if 2*a.1+a.2 < 16 then [a] else band (2*a.1+a.2)

def boxes (s : List ℕ) := s.flatMap decode
def job (t : Bid) : Triple := (boxes t.a, boxes t.b, boxes t.c)
def exchange (p : Triple) : Triple := (p.2.1,p.1,p.2.2)
def cycle (p : Triple) : Triple := (p.2.1,p.2.2,p.1)
def twice (t : Bid) : Bool := t.a != t.b
def copies (t : Bid) : List Triple :=
  if twice t then [job t, exchange (job t)] else [job t]

def orderOf (p : Triple) : ℕ :=
  let a := (p.1.headD (0,0)).2
  let b := (p.2.1.headD (0,0)).2
  let c := p.2.2.headD (0,0)
  if 16 ≤ 2*c.1+c.2 ∨ (a ≤ c.2 ∧ b ≤ c.2) then 0 else if b ≤ a then 1 else 2

def orient (p : Triple) : Triple :=
  if orderOf p = 0 then p else if orderOf p = 1 then cycle p else cycle (cycle p)

def mult (t : Bid) := if twice t then 2 else 1

end Strichartz.Free.Gauss.Zonal
