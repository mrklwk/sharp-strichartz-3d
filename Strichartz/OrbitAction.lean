module

public import Strichartz.OrbitColumn
import all Strichartz.OrbitColumn
public import Strichartz.OrbitTwist
import all Strichartz.OrbitTwist
public import Strichartz.OrbitMean
import all Strichartz.OrbitMean
public import Strichartz.BasisColumnTest
import all Strichartz.BasisColumnTest

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! At reflection, the sum coordinates stay fixed while the circular
difference coordinates are exchanged. This determines the action of
the collision projection on every column. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Gauss.Signed.Coordinates
open ProductL2 Stability.Hermite

def shiftedTotal (t k : Index) : Index := (t.1-k.1+k.2,t.2-k.2+k.1)

theorem swapped_mem (t k : Index) :
    k.swap ∈ box (shiftedTotal t k).1 (shiftedTotal t k).2 := by
  simp [shiftedTotal,box]

variable {a : ℂ} {p : PlaneH} {hp : Width a p} (w : Coordinates hp)

theorem column_reflection (t k : Index) (hk : k ∈ box t.1 t.2) (θ : ℝ) :
    circleTwist θ (pairColumn w.polar t k) =
      (rot θ ^ k.1 * back θ ^ k.2) • pairColumn w.polar (shiftedTotal t k) k.swap := by
  apply w.pulses_ext
  intro x y u v
  rw [twist_inner,w.twist_pulse,inner_smul_left,w.column_pulse t k hk,
    w.column_pulse _ _ (swapped_mem t k),map_mul,map_pow,map_pow,rot_back,back_rot]
  have h₁ : twistU θ x y u v = twistX θ u v x y := by unfold twistX twistU twistDot; ring
  have h₂ : twistV θ x y u v = twistY θ u v x y := by unfold twistV twistY twistDot; ring
  have h₃ : twistX θ x y u v = twistU θ u v x y := by unfold twistX twistU twistDot; ring
  have h₄ : twistY θ x y u v = twistV θ u v x y := by unfold twistV twistY twistDot; ring
  simp only [h₁,h₂,h₃,h₄,sumMinus,sumPlus,diffMinus,diffPlus,
    minus_sum,plus_sum,minus_diff,plus_diff,mon_mul,shiftedTotal,Prod.fst_swap,
    Prod.snd_swap,Nat.add_sub_cancel]
  ring

theorem column_projection (t k : Index) (hk : k ∈ box t.1 t.2) :
    Stability.Q (pairColumn w.polar t k) =
      if k.1 = k.2 then 0 else pairColumn w.polar t k := by
  refine q_of_twist _ (pairColumn w.polar (shiftedTotal t k) k.swap) _ _ ?_
    (w.column_reflection t k hk)
  intro he
  have hs : k.swap = k := Prod.ext he.symm he
  have ht : shiftedTotal t k = t := by
    simp only [box,mem_product,mem_range_succ_iff] at hk
    apply Prod.ext <;> dsimp [shiftedTotal] <;> omega
  rw [hs,ht]

end Strichartz.Free.Gauss.Signed.Coordinates

namespace Strichartz.Free.Stability.Hermite
open Gauss

theorem all_columns : EvenColumns := by
  intro a p hp t k _ hk _
  let w := Signed.Coordinates.standard hp
  rw [w.column_projection t k hk]
  split
  · simp
  · exact column_unit w.polar_orth hk

theorem full_frames : Frames := frames_of_even all_columns

end Strichartz.Free.Stability.Hermite
