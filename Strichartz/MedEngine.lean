module

public import Std
import all Std

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

@[expose] public section

/-! # Integer tests for the middle degrees

All calculations, including the two divisions in the proposed
square root and the rounding of the pivots, are checked by inequalities
or used in one direction only. Bounded arithmetic is confined to the
signed dot product. The separate sum of squares uses arbitrary
precision integers. -/
namespace Strichartz.Med

structure Cached (α : Type) where
  size : Nat
  get : Nat → α

@[noinline] def cache (n : Nat) (f : Nat → α) : Cached α :=
  let x := Vector.ofFn (fun i : Fin n => f i)
  ⟨n,fun i => if h : i < n then x[i] else f i⟩

abbrev Mat := Nat → Nat → Int

@[noinline] def store (n : Nat) (f : Mat) : Cached (Nat → Int) :=
  let x := cache n (fun i => cache n (f i))
  ⟨n,fun i => (x.get i).get⟩

def sumI (n : Nat) (f : Nat → Int) := n.fold (fun i _ s => s + f i) 0

def fac (n : Nat) := n.fold (fun i _ s => s*(i+1)) 1

def choose (n k : Nat) := if k ≤ n then fac n / (fac k * fac (n-k)) else 0

def krelation (C : Nat → Nat → Nat) (n i r : Nat) : Int :=
  sumI (r+1) fun k => (-1:Int)^k * C i k * C (n-i) (r-k)

structure Bin where
  C : Nat → Nat → Nat
  K : Nat → Nat → Nat → Int

def step (C : Nat → Nat → Nat) (d : Nat) (p : Mat) (i r : Nat) : Int :=
  if i = 0 then C (d+1) r
  else p (i-1) r - (if r=0 then 0 else p (i-1) (r-1))

def layers (N : Nat) (C : Nat → Nat → Nat) : Nat → Cached Mat
  | 0 => let low := store (N+1) (krelation C 0)
         ⟨0, fun d => if d = 0 then low.get else krelation C d⟩
  | d+1 =>
    let old := layers N C d
    let p := old.get d
    let v := cache (d+2) fun i => cache (N+1) (step C d p i)
    ⟨d+1, fun e => if e = d+1 then fun i => (v.get i).get else old.get e⟩

@[noinline] def bin (n : Nat) : Bin :=
  let cv := cache (n+1) fun i => cache (i+1) (choose i)
  let C := fun i => (cv.get i).get
  let kv := cache (n+1) (layers n C n).get
  ⟨C,kv.get⟩

structure Data where
  L : Nat
  c : Nat
  h : Int
  lam : Rat
  lo : Rat
  hi : Rat
  words : Array (Nat × Int)

def Data.read (r : Data) (i j : Nat) : Nat × Int :=
  if i+j < r.L then r.words[i*r.L+j]?.getD (r.c,r.h) else (r.c,r.h)

def line (l v : Rat) := (Rat.floor (v*10^15), Rat.floor ((1-29/200*(1+v)*(1+v+2*l*v))*10^21))

def val (p : Int × Int) (x : Nat) := p.1*x+p.2

def wInt (h : Int) (u v : Int × Int) (i j : Nat × Int) : Int :=
  min (val u (i.1+j.1)) (val v (i.1+j.1)) - i.2 - j.2 + h

def edge (l : Rat) (y n b : Nat) :=
  Rat.floor ((1-((y:Rat)/10^6+(l/2)^2*(1-2*(b:Rat)/2^n))/(1+l/2)^2)*10^21)

def valid (i j : Nat) := 2 ≤ max i j
instance (i j : Nat) : Decidable (valid i j) := inferInstanceAs (Decidable (2 ≤ max i j))

def W (r : Data) (p q : Int × Int) (a b : Nat) (e : Int) (i j : Nat) : Int :=
  if i=0 ∧ j=0 ∨ i=a ∧ j=b then e
  else if valid i j ∧ valid (a-i) (b-j) then
    wInt r.h p q (r.read i j) (r.read (a-i) (b-j))
  else 0

def mass := 10^21

def delta (w : Int) : Nat :=
  if 0 < w then (mass^2 / w.toNat)+1 else 0

def tests (a b : Nat) (w : Mat) :=
  (List.range (a+1)).all fun i => (List.range (b+1)).all fun j =>
    decide ((i=0 ∧ j=0 ∨ i=a ∧ j=b ∨ valid i j ∧ valid (a-i) (b-j)) → 0 < w i j)

def validColumn (a b : Nat) (w : Mat) :=
  (List.range (a+1)).all fun i => (List.range (b+1)).all fun j =>
    decide ((valid i j ∧ valid (a-i) (b-j)) → (mass:Int) < w i j)

def colPart (u : Bin) (a b : Nat) (w : Mat) (i j : Nat) : Int :=
  if valid i j ∧ valid (a-i) (b-j) then
    2 * (u.C a i:Int) * u.C b j * (u.K (a+b) (i+j) b)^2 * delta (w i j - mass)
  else 0

def col (u : Bin) (a b : Nat) (e : Int) (w : Mat) : Bool :=
  validColumn a b w &&
  let d : Int := 2^(a+b)
  let g := d - 2 * (u.C (a+b) b:Int)
  let m := (mass:Int)
  let t := sumI (a+1) fun i => sumI (b+1) fun j => colPart u a b w i j
  decide ((m-e)*(g*d*m+t) ≤ g*g*m*m ∧ e ≤ m)

def update (A : Mat) (p : Nat) (i j : Nat) :=
  A i j - (A i p * A j p) / A p p - (if i = j then (p:Int) else 0)

def sweep : Nat → Mat → Bool
  | 0, _ => true
  | p+1, A => decide (0 < A p p) && sweep p (store p (update A p)).get

def iterate (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => let y := (x+n/x)/2; if y < x then iterate n k y else x

def root (n : Nat) := iterate n 16 (2^((n.log2+2)/2))
def scale : Nat := 2^30

def coeff (c d : Nat) (k : Int) : Int64 :=
  let m := root ((scale^2 * c * k.natAbs^2) / d)
  Int64.ofInt (if k < 0 then -(m:Int) else (m:Int))

def approx (c d : Nat) (k : Int) (z : Int64) : Bool :=
  let v := z.toInt.natAbs
  let m := (scale^2 * c * k.natAbs^2) / d
  decide (v*v ≤ m ∧ m < (v+1)*(v+1) ∧ 0 ≤ z.toInt * k)

abbrev Grid (a b : Nat) := Vector (Vector Int64 (b+1)) (a+1)

def norm2 (a b : Nat) (x : Grid a b) :=
  (a+1).fold (fun i hi s => (b+1).fold (fun j hj t =>
    t + (x[i][j].toInt)^2) s) (0:Int)

def dot (a b : Nat) (x y : Grid a b) :=
  (a+1).fold (fun i hi s => (b+1).fold (fun j hj t =>
    t + x[i][j]*y[i][j]) s) (0:Int64)

def gram (a b e : Nat) (X : Nat → Grid a b) : Mat :=
  fun r t => (if r=t then ((scale-e:Int)^2) else 0) - (dot a b (X r) (X t)).toInt

def makeGrid (a b : Nat) (c : Nat → Nat → Nat) (d : Nat) (k : Mat) : Grid a b :=
  Vector.ofFn fun i => Vector.ofFn fun j => coeff (c i j) d (k i j)

def gridAt (a b : Nat) (x : Grid a b) (i j : Nat) :=
  if h : i ≤ a ∧ j ≤ b then x[i][j] else (0:Int64)

def gridOK (a b : Nat) (c : Nat → Nat → Nat) (d : Nat) (k : Mat) (x : Grid a b) :=
  (List.range (a+1)).all fun i => (List.range (b+1)).all fun j =>
    approx (c i j) d (k i j) (gridAt a b x i j)

def checkGrids (a b : Nat) (c : Nat → Nat → Nat) (d : Nat → Nat)
    (k : Nat → Mat) (X : Nat → Grid a b) : Bool :=
  let n := min a b+1
  let e := root ((a+1)*(b+1)*n)+1
  decide ((a+1)*(b+1)*n ≤ e^2 ∧ e < scale) &&
    ((List.range n).all fun r =>
      decide (norm2 a b (X r) ≤ 2^62) && gridOK a b c (d r) (k r) (X r)) &&
    sweep n (store n (gram a b e X)).get

def coeffC (u : Bin) (a b : Nat) (w : Mat) (i j : Nat) :=
  delta (w i j) * u.C a i * u.C b j

def coeffD (u : Bin) (a b : Nat) (r : Nat) :=
  mass * 2^(a+b) * u.C a r * u.C b r

def coeffK (u : Bin) (a b : Nat) (r i j : Nat) :=
  u.K a i r * u.K b j r

def matrix (u : Bin) (a b : Nat) (w : Mat) : Bool :=
  let cm := cache (a+1) fun i => cache (b+1) (coeffC u a b w i)
  let c := fun i => (cm.get i).get
  let d := coeffD u a b
  let k := coeffK u a b
  let X := cache (min a b+1) fun r => makeGrid a b c (d r) (k r)
  checkGrids a b c d k X.get

def central (u : Bin) (r : Data) (a b : Nat) : Bool :=
  let e := edge r.lam (r.read a b).1 (a+b) (u.C (a+b) b)
  let w := (store (a+b+1) (W r (line r.lam r.lo) (line r.lam r.hi) a b e)).get
  tests a b w && (col u a b e w || matrix u a b w)

end Strichartz.Med
