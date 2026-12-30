module

public import Strichartz.CostGrid
import all Strichartz.CostGrid

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Cost

def Q : ℕ := 10000000000
def ids (s : List ℕ) : Bag := s.map fun i => (i,1)
def unit : Bag := ids (List.range 100)
def scale (n : ℕ) (s : Bag) : Bag := s.map fun i => (i.1,n*i.2)
def stretch (n : ℕ) (g : Grid) : Grid := g.map fun a => (scale n a.1,a.2)
def symm (g : Grid) := g ++ g.map Prod.swap
def diag (g : Grid) : Grid := g.flatMap fun a => [(a.1,a.1),(a.2,a.2)]
def cross (g : Grid) : Grid := g.flatMap fun a => [(a.1,a.2),(a.2,a.1)]

structure Fee where
  u : ℕ
  v : ℕ
  w : ℕ

def Fee.good (f : Fee) := decide (f.w^2 ≤ f.u*f.v*Q^2)
def enough (n d w : ℕ) := decide (0 < d ∧ 172^2*n*Q^4 ≤ 4*w^2*d*1000^2)

structure Bid where
  a : List ℕ
  b : List ℕ
  c : List ℕ
  n : ℕ
  d : ℕ
  f : Fee
  g : Fee
  h : Fee

def Bid.good (t : Bid) := t.f.good && t.g.good && t.h.good &&
  enough t.n t.d (t.f.w + t.g.w + t.h.w)

def Bid.pairs (t : Bid) : Grid :=
  [(scale t.f.u (ids t.b),ids t.c),(scale t.g.u (ids t.a),ids t.c),
   (scale t.h.u (ids t.a),ids t.b)]
def Bid.lin (t : Bid) : Bag :=
  scale t.f.v (ids t.a) ++ scale t.g.v (ids t.b) ++ scale t.h.v (ids t.c)

structure Tail where
  g : Grid
  c : List ℕ
  f : Fee

def Tail.good (t : Tail) := t.f.good && enough 47 50 t.f.w
def Tail.pairs (t : Tail) := stretch t.f.u t.g
def Tail.lin (t : Tail) := scale t.f.v (ids t.c)

structure Book where
  bids : List Bid
  tails : List Tail
  coeff : Bag
  squares : Grid

def Book.lin (s : Book) := s.coeff ++ s.bids.flatMap Bid.lin ++ s.tails.flatMap Tail.lin
def Book.pay (s : Book) := s.bids.flatMap Bid.pairs ++ s.tails.flatMap Tail.pairs ++ [(s.lin,unit)]
def Book.debit (s : Book) := symm (stretch Q s.pay ++ diag s.squares)
def Book.credit (s : Book) := symm ([(scale (4459*10^16) unit,unit)] ++ cross s.squares)
def Book.ok (s : Book) :=
  s.bids.all Bid.good && s.tails.all Tail.good &&
  decide (encode 1 s.debit < half) && decide (encode 1 s.credit < half) &&
  check 10000 (encode base s.debit) (encode base s.credit)

end Strichartz.Cost
