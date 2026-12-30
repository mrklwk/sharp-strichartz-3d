module

public import Strichartz.SignPlaneMatrix
import all Strichartz.SignPlaneMatrix
public import Strichartz.ProductL2
import all Strichartz.ProductL2

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Summing the signed projection blocks, including the exceptional ground
block. Only the even part in the difference variable contributes. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace Strichartz.Projection.Schur
open Free ProductL2

def evenPart (u v : LineH) := (1/2:ℝ) • (tensor u v + tensor v u)

theorem evenPart_norm (u : LineH) {v : LineH} (hv : ‖v‖ = 1) :
    ‖evenPart u v‖ ≤ ‖u‖ := by
  have ht := norm_add_le (tensor u v) (tensor v u)
  rw [norm_tensor,norm_tensor,hv] at ht
  rw [evenPart,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [ht]

theorem evenPart_half {u v : LineH} (hv : ‖v‖ = 1) (hu : ⟪u,v⟫_ℂ = 0) :
    2*‖evenPart u v‖^2 = ‖u‖^2 := by
  rw [evenPart,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
    mul_pow,norm_add_sq (𝕜 := ℂ),inner_tensor,hu,zero_mul,map_zero,norm_tensor,norm_tensor,hv]
  ring

theorem evenPart_bound {u v : LineH} (hv : ‖v‖ = 1) {i l : ℕ}
    (ht : twice i l = 2 → ⟪u,v⟫_ℂ = 0) :
    charge i l * ‖evenPart u v‖^2 ≤ (delta i l - s*entry y l i i) * ‖u‖^2 := by
  rw [charge,mul_comm (twice i l : ℝ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (slack_pos i l).le
  by_cases hh : twice i l = 2
  · rw [hh,Nat.cast_ofNat,evenPart_half hv (ht hh)]
  · have hh' : twice i l = 1 := by unfold twice at hh ⊢; split <;> simp_all
    rw [hh',Nat.cast_one,one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (evenPart_norm u hv) _

abbrev Mode := ℕ × ℕ × Fin 2

def groundW (d : Mode) : ℝ := if 2*d.1+d.2.1 = 0 then 1 else 0

theorem delta_eq (d : Mode) : delta d.1 d.2.1 = R + (Q-R) * groundW d := by
  unfold delta dy R Q groundW
  split <;> norm_num

structure Block where
  n : ℕ
  l : ℕ
  sign : Fin 2
  a : ℕ → ℂ

namespace Block
variable (d : Block)

def zero := if d.n+d.l = 0 then ‖d.a 0‖^2 else 0
def slot (k : Mode) :=
  ∑ i ∈ range (d.n+1), if (i,d.l,d.sign) = k then ‖d.a i‖^2 else 0
def pay := ∑ i ∈ range (d.n+1), charge i d.l * ‖d.a i‖^2

theorem slot_nonneg (k : Mode) : 0 ≤ d.slot k := by
  refine sum_nonneg (fun i _ => ?_)
  split <;> positivity

theorem pay_sum : HasSum (fun k : Mode => charge k.1 k.2.1 * d.slot k) d.pay := by
  simp only [slot,pay,mul_sum]
  refine hasSum_sum (fun i _ => ?_)
  refine (hasSum_ite_eq (i,d.l,d.sign) _).congr_fun fun k => ?_
  by_cases hk : (i,d.l,d.sign) = k
  · subst k; simp
  · simp [hk,Ne.symm hk]

theorem bound : m * form d.n d.l d.a - (m+s-Q) * d.zero ≤ d.pay := by
  by_cases h : d.n + d.l = 0
  · have hn := (Nat.add_eq_zero_iff.mp h).1
    have hl := (Nat.add_eq_zero_iff.mp h).2
    simp [pay,zero,hn,hl,ground,charge,twice,delta,dy,entry,atom,Q]
    linarith
  · simpa only [zero,if_neg h,mul_zero,sub_zero,pay] using matrix_bound (Nat.pos_of_ne_zero h) d.a
end Block

/-- The identities needed from the oscillator expansion. Each block
has fixed sign, angular order, sum mode and total energy. In frequency
zero the redundant sign can be set identically to zero. -/
structure Expansion (M B mass ground zero : ℝ) (v : LineH) where
  ι : Type
  block : ι → Block
  u : Mode → LineH
  total : HasSum (fun d => ‖u d‖^2) mass
  planar : HasSum (fun d => groundW d * ‖u d‖^2) ground
  diagonal : HasSum (fun d => entry y d.2.1 d.1 d.1 * ‖u d‖^2) B
  weighted : HasSum (fun i => form (block i).n (block i).l (block i).a) M
  base : HasSum (fun i => (block i).zero) zero
  tangent : ∀ d, twice d.1 d.2.1 = 2 → ⟪u d,v⟫_ℂ = 0
  difference : ∀ d, HasSum (fun i => (block i).slot d) (‖evenPart (u d) v‖^2)

namespace Expansion
variable {M B mass base zero : ℝ} {v : LineH}
    (e : Expansion M B mass base zero v)

theorem finite_bound (hv : ‖v‖ = 1) (T : Finset e.ι) :
    ∑ i ∈ T, (e.block i).pay ≤ R * mass + (Q-R)*base - s*B := by
  have H := hasSum_sum (s := T) fun i _ => (e.block i).pay_sum
  refine hasSum_le ?_ H (((e.total.mul_left R).add
    (e.planar.mul_left (Q-R))).sub (e.diagonal.mul_left s))
  intro d
  simp only [← mul_sum]
  have h := (e.difference d).summable.sum_le_tsum T (fun i _ => (e.block i).slot_nonneg d)
  rw [(e.difference d).tsum_eq] at h
  refine ((mul_le_mul_of_nonneg_left h (charge_pos d.1 d.2.1).le).trans
    (evenPart_bound hv (e.tangent d))).trans_eq ?_
  rw [delta_eq]
  ring

theorem bound (hv : ‖v‖ = 1) (e : Expansion M B mass base zero v) :
    m*M+s*B ≤ R*mass+(Q-R)*base+(m+s-Q)*zero := by
  have h : m*M-(m+s-Q)*zero ≤ R*mass+(Q-R)*base-s*B := by
    refine le_of_tendsto ((e.weighted.mul_left m).sub (e.base.mul_left (m+s-Q))) ?_
    exact Filter.Eventually.of_forall fun T =>
      (sum_le_sum (fun i _ => (e.block i).bound)).trans (e.finite_bound hv T)
  linarith only [h]

end Expansion
end Strichartz.Projection.Schur
