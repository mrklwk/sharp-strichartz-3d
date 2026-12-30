module

public import Strichartz.OrbitPowers
import all Strichartz.OrbitPowers
public import Strichartz.OrbitCharacter
import all Strichartz.OrbitCharacter
public import Strichartz.BasisColumnInverse
import all Strichartz.BasisColumnInverse

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Evaluation of circular Hermites and their two-particle columns
on coherent packets. The total indices split into sum and difference
indices without any infinite summation. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Stability.Hermite
open Line.Fock.Basis (mix)
variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem mon_mul (c z : ℂ) (n : ℕ) : mon (c*z) n = c^n * mon z n := by
  rw [mon,mon,mul_pow,mul_div_assoc]

theorem polar_pulse (i : Index) (x y : ℂ) :
    ⟪w.polar i,w.pulse x y⟫_ℂ = mon (minus x y) i.1 * mon (plus x y) i.2 := by
  rw [w.polar_mix,Angular.mix,sum_inner]
  simp only [inner_smul_left,Complex.conj_ofReal,map_pow,Complex.conj_I,w.basis_pulse]
  have h := R_power (i.1+i.2) i.2 (by omega) x (-Complex.I*y)
  rw [Nat.add_sub_cancel,neg_mul,neg_neg] at h
  unfold minus plus
  rw [neg_mul,← h,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [← neg_mul,mon_mul]
  ring

def sumMinus (x y u v : ℂ) := mix (minus x y) (minus u v)
def sumPlus (x y u v : ℂ) := mix (plus x y) (plus u v)
def diffMinus (x y u v : ℂ) := mix (minus x y) (-minus u v)
def diffPlus (x y u v : ℂ) := mix (plus x y) (-plus u v)

theorem column_pulse (t k : Index) (hk : k ∈ box t.1 t.2) (x y u v : ℂ) :
    ⟪pairColumn w.polar t k,tensor (w.pulse x y) (w.pulse u v)⟫_ℂ =
    (mon (sumMinus u v x y) (t.1-k.1) * mon (diffMinus u v x y) k.1) *
    (mon (sumPlus u v x y) (t.2-k.2) * mon (diffPlus u v x y) k.2) := by
  simp only [box,mem_product,mem_range_succ_iff] at hk
  rw [column_inner,box,sum_product,sumMinus,sumPlus,diffMinus,diffPlus,
    ← R_power t.1 k.1 hk.1,← R_power t.2 k.2 hk.2,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [W,pairCoeff,inner_tensor,w.polar_pulse,other,Complex.ofReal_mul]
  ring

end Strichartz.Free.Gauss.Signed.Coordinates
