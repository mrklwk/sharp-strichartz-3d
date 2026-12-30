module

public import Strichartz.DensePlaneField
import all Strichartz.DensePlaneField
public import Strichartz.PairProjection
import all Strichartz.PairProjection
public import Strichartz.DiagonalSpan
import all Strichartz.DiagonalSpan
public import Strichartz.OptimalRotation
import all Strichartz.OptimalRotation

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The planar bound and the factor one half for orthogonal inputs -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free
open Lens ProductL2

theorem pair_exchange (S : Set PlaneH) (p q : PlaneH) : pairProj S p q = pairProj S q p := by
  apply projectOn_eq
  rintro _ ⟨v,_,rfl⟩
  rw [inner_tensor,inner_tensor,mul_comm]

theorem pair_bound (S : Set PlaneH) {p q : PlaneH} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖pairProj S p q‖^2 ≤ 1 := by
  have h := projectOn_bound (pairSet S) (tensor p q)
  rw [norm_tensor,hp,hq,one_mul] at h
  exact pow_le_one₀ (norm_nonneg _) h

theorem pair_half (S : Set PlaneH) {p q : PlaneH}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ho : ⟪p,q⟫_ℂ = 0) :
    ‖pairProj S p q‖^2 ≤ 1/2 := by
  have h := projectOn_bound (pairSet S) (tensor p q + tensor q p)
  rw [map_add] at h
  change ‖pairProj S p q + pairProj S q p‖ ≤ _ at h
  rw [← pair_exchange S p q,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [norm_add_sq (𝕜 := ℂ), inner_tensor,ho,zero_mul,map_zero,norm_tensor,norm_tensor,hp,hq] at hs
  linarith only [hs]

end Strichartz.Free

namespace Strichartz.Free.Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem first_sq_le : d.first^2 ≤ 1 :=
  le_hasSum d.mass (.inl ()) (fun _ _ => sq_nonneg _)

def tailFourth := Real.sqrt (purity F - d.first^4)

theorem tail_fourth_sum :
    HasSum (fun i : ι => (d.a (.inr i)^2)^2) (d.tailFourth^2) := by
  have hs : HasSum (fun i => d.a (.inr i)^4) (purity F - d.first^4) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) d.fourth
  rw [tailFourth,Real.sq_sqrt (hs.nonneg fun i => by positivity)]
  simpa only [← pow_mul] using hs

theorem purity_split : purity F = (d.first^2)^2 + d.tailFourth^2 := by
  have hs : HasSum (fun i => d.a (.inr i)^4) (purity F - d.first^4) :=
    Svd.split_sum (Equiv.refl (Unit ⊕ ι)) d.fourth
  rw [tailFourth,Real.sq_sqrt (hs.nonneg fun i => by positivity)]
  ring

theorem tailFourth_le : d.tailFourth ≤ 1 - d.first^2 := by
  have ht := d.tail_mass.nonneg fun _ => sq_nonneg _
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) ht).mp ?_
  rw [sq (1 - d.first^2)]
  exact hasSum_le (fun i => by
    rw [sq (d.a (.inr i) ^ 2)]
    exact mul_le_mul_of_nonneg_left (le_hasSum d.tail_mass i (fun _ _ => sq_nonneg _))
      (sq_nonneg _)) d.tail_fourth_sum (d.tail_mass.mul_right _)

end Strichartz.Free.Decomposition
