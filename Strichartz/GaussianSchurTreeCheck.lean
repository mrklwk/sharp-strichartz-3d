module

public import Strichartz.GaussianSchurTreeData
import all Strichartz.GaussianSchurTreeData

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.GaussianMoments.SchurTree
def mScale : ℕ := 531691198313966349161522824112137830400000
def eScale : ℕ := 825200285140037392742132567199427489252880424183529472
def kScale : ℕ := 189456694038877890625
def lScale : ℕ := 3300801140560149570968530268797709957011521696734117888000
def leftScale : ℕ := 78125
def totalScale : ℕ := 76624777043294442917917351357515459180936956109180108800000000000
def rightScale : ℕ := 226156424291633194186662080095093570025917938800079226639565593765455331328
def baseScale : ℕ := 904625697166532776746648320380374280103671755200316906558262375061821325312000000

def positiveDenominator (i j : ℕ) : ℤ :=
  (m j)*(mScale:ℤ)+57659*(4*(i:ℤ)^3-3*i-3)*eScale-
  (kappaFloor+1 : ℕ)*(i:ℤ)^2*j*kScale

def signedNumerator (i j : ℕ) : ℤ :=
  (c j)*(mScale:ℤ)-(kappaFloor:ℤ)*(i:ℤ)^2*j*kScale-(centers i)*(lScale:ℤ)

def termCheck (i j a : ℕ) : Bool :=
  let p := positiveDenominator i j
  let b := signedNumerator i j
  let b' := b-(i:ℤ)^2*j*kScale
  decide (0<p) && decide ((weights j) * max (b.natAbs^2) (b'.natAbs^2)*quotientScale ≤
    a * Certificate.scale*p.toNat*commonDenominator)

def endpointCheck (i : ℕ) (a : ℕ → ℕ) : Bool :=
  (List.range 513).all (fun j => termCheck i j (a j)) && decide (
    ((kappaFloor+1)*(sqrtFloor+1) : ℕ)*(i:ℤ)^2*leftScale+
      ((List.range 513).foldl (fun s j => s+a j) 0 : ℕ)*(totalScale:ℤ) <
    74841*(4*(i:ℤ)^3-3*i-3)*rightScale+30930*(baseScale:ℤ))

def roundedTerm (i j : ℕ) : ℕ :=
  let p := positiveDenominator i j
  let b := signedNumerator i j
  let b' := b-(i:ℤ)^2*j*kScale
  let den := Certificate.scale*p.toNat*commonDenominator
  let num := weights j * max (b.natAbs^2) (b'.natAbs^2)*quotientScale
  (num+den-1)/den

def roundedEndpoint (i : ℕ) : Bool := endpointCheck i (roundedTerm i)

end Strichartz.GaussianMoments.SchurTree
