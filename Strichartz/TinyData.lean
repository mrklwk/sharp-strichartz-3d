module

public import Strichartz.HermiteExact
import all Strichartz.HermiteExact
public import Strichartz.MedBareiss
import all Strichartz.MedBareiss

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Rational corrections for low-degree planar blocks

Use normalized variables $u_i=f_i/\sqrt{i!}$ so that all coefficients
in the fourth degree forms are rational. Each correction is a sum of
squared moduli grouped by the difference of two indices. The extra
coordinate represents the total mass outside the ground state. -/
namespace Strichartz.Free.Stability.Hermite.Squares
open Finset Gauss
open scoped ComplexConjugate
set_option maxHeartbeats 1200000

abbrev Pair := Index × Index
abbrev Tag := Option Pair
abbrev Diff := Fin 29 × Fin 29

def fac (i : Index) : ℕ := i.1.factorial * i.2.factorial

theorem fac_pos (i : Index) : 0 < fac i := by
  exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

def valid (i : Index) := i = (0,0) ∨ 2 ≤ max i.1 i.2
instance (i : Index) : Decidable (valid i) := by unfold valid; infer_instance

def active (p : Pair) := p.1.1+p.1.2+(p.2.1+p.2.2) ≤ 14 ∧
  valid p.1 ∧ valid p.2 ∧ p ≠ ((0,0),(0,0))

instance (p : Pair) : Decidable (active p) := by unfold active; infer_instance

def delta (a b : ℕ) : Fin 29 := ⟨(a+14-b)%29, Nat.mod_lt _ (by decide)⟩

def diff : Tag → Diff
  | none => (14,14)
  | some (i,k) => (delta i.1 k.1,delta i.2 k.2)

theorem delta_iff {a b c d : ℕ} (ha : a ≤ 14) (hb : b ≤ 14)
    (hc : c ≤ 14) (hd : d ≤ 14) :
    delta a b = delta c d ↔ a+d=c+b := by
  simp only [delta,Fin.mk.injEq,Nat.mod_eq_of_lt (show a+14-b < 29 by omega),
    Nat.mod_eq_of_lt (show c+14-d < 29 by omega)]
  omega

abbrev base := box 14 14

def pairs := base ×ˢ base

structure Data where
  size : ℕ
  mult : ℕ
  coeff : Tag → ℕ → ℤ

namespace Data
variable (g : Data)

def weight := (g.mult : ℚ)/10^21
def coeffAt : Tag → ℕ → ℤ
  | none => g.coeff none
  | some p => if active p then g.coeff (some p) else fun _ => 0

def dot (p q : Tag) : ℤ :=
  ∑ i ∈ range g.size, g.coeffAt p i * g.coeffAt q i

def H (p q : Tag) : ℚ := if diff p = diff q then g.weight * g.dot p q else 0
theorem gram : Zonal.Gram (fun p q => (g.H p q : ℝ)) := by
  have hw : 0 ≤ (g.weight:ℝ) := by unfold weight; push_cast; positivity
  have hg : Zonal.Gram (fun p q => (g.dot p q:ℝ)) := by
    refine ⟨Fin g.size,inferInstance,fun p i => (g.coeffAt p i.val:ℝ),?_⟩
    intro p q
    simp only [dot,Int.cast_sum,Int.cast_mul]
    exact (Fin.sum_univ_eq_sum_range (fun i => (g.coeffAt p i:ℝ) * g.coeffAt q i) g.size).symm
  have hd : Zonal.Gram (fun x y : Diff => if x = y then (1:ℝ) else 0) := by
    refine ⟨Diff,inferInstance,fun x k => if x=k then 1 else 0,?_⟩
    intro x y
    simp
  have hh := ((hd.prod hg diff id).pull id (fun _ => 1) hw)
  simpa only [H,id_eq,one_mul,ite_mul,zero_mul,mul_ite,mul_zero,apply_ite,
    Rat.cast_zero,Rat.cast_mul,Rat.cast_intCast] using hh

theorem symm (p q : Tag) : g.H p q = g.H q p := by
  simp only [H,dot,eq_comm (a:=diff p) (b:=diff q),
    mul_comm (g.coeffAt p _) (g.coeffAt q _)]

theorem zero {p : Pair} (hp : ¬active p) (q : Tag) : g.H (some p) q = 0 := by
  simp [H,dot,coeffAt,hp]

end Data
end Strichartz.Free.Stability.Hermite.Squares
