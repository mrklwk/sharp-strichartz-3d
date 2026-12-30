module

public import Strichartz.SphGroup
import all Strichartz.SphGroup
public import Strichartz.SphBook
import all Strichartz.SphBook
public import Strichartz.SphAssemble
import all Strichartz.SphAssemble

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Permuting the mode lists in the cubic estimate

The coefficient and the product of the three masses are unchanged
under simultaneous cyclic permutation of the functions and lists.
Thus the estimate may use any one of the three lists as its output.
-/
noncomputable section
namespace Strichartz.Free.Gauss.Zonal
open Cost

theorem cycle_sum3 (μ : SphereMean) (S : Finset R3) (u v z : R3 → ℂ) (p : Triple) :
    sum3 (value3 μ S u v z) p = sum3 (value3 μ S v z u) (cycle p) := by
  unfold sum3 cycle
  rw [lsum_comm p.1 p.2.1 (fun a b => lsum p.2.2 (value3 μ S u v z a b))]
  refine lsum_congr fun b _ => ?_
  rw [lsum_comm p.1 p.2.2 (fun a c => value3 μ S u v z a b c)]
  exact lsum_congr fun c _ => lsum_congr fun a _ => value3_cycle μ S u v z a b c

theorem swap_sum3 (μ : SphereMean) (S : Finset R3) (u z : R3 → ℂ) (p : Triple) :
    sum3 (value3 μ S u u z) (exchange p) = sum3 (value3 μ S u u z) p := by
  unfold sum3 exchange
  rw [lsum_comm p.1 p.2.1 (fun a b => lsum p.2.2 (value3 μ S u u z a b))]
  exact lsum_congr fun b _ => lsum_congr fun a _ =>
    lsum_congr fun c _ => value3_swap μ S u u z b a c

theorem orient_bound {μ : SphereMean} {L : ℕ → ℕ → ℕ → ℚ} (h : Spherical μ L)
    (S : Finset R3) (u v z : R3 → ℂ) (p : Triple) (hd : ((orient p).2.2.map Prod.snd).Nodup)
    (m Q : ℝ) (ht : ∀ c ∈ (orient p).2.2, m^2 * totalRate L (orient p) c ≤ Q) :
    (m * sum3 (value3 μ S u v z) p)^2 ≤ Q *
      (lsum p.1 (sphMass S u) * lsum p.2.1 (sphMass S v) * lsum p.2.2 (sphMass S z)) := by
  by_cases h₀ : orderOf p = 0
  · simp only [orient,if_pos h₀] at hd ht
    exact sph_group_bound h S u v z p hd m Q ht
  rw [cycle_sum3 μ S u v z p]
  by_cases h₁ : orderOf p = 1
  · simp only [orient,if_neg h₀,if_pos h₁] at hd ht
    refine (sph_group_bound h S v z u (cycle p) hd m Q ht).trans_eq ?_
    simp only [cycle]
    ring
  · simp only [orient,if_neg h₀,if_neg h₁] at hd ht
    rw [cycle_sum3 μ S v z u (cycle p)]
    refine (sph_group_bound h S z u v (cycle (cycle p)) hd m Q ht).trans_eq ?_
    simp only [cycle]
    ring

end Strichartz.Free.Gauss.Zonal
