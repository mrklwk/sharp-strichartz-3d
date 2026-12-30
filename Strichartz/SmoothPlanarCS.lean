module

public import Strichartz.SmoothPlaneWeight
import all Strichartz.SmoothPlaneWeight
public import Mathlib.Algebra.QuadraticDiscriminant
import all Mathlib.Algebra.QuadraticDiscriminant

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The averaged planar moment at an optimal rotation

Test the finite Gram quadratic form on one coordinate minus a scalar
multiple of the masses. Its discriminant controls each truncated row.
This does not require a positive lower bound on any diagonal entry.
-/
noncomputable section
open MeasureTheory Filter
namespace Strichartz.Free.Decomposition

private theorem finite_row_cs {I : Type} (X : I → I → ℝ) (m : I → ℝ) (S : Finset I)
    (hs : ∀ i j, X i j = X j i)
    (hp : ∀ w : I → ℝ, 0 ≤ ∑ j ∈ S, ∑ k ∈ S, w j * w k * X j k)
    (i : I) (hi : i ∈ S) :
    (∑ j ∈ S, m j * X i j)^2 ≤ X i i * (∑ j ∈ S, ∑ k ∈ S, m j*m k*X j k) := by
  classical
  let r := ∑ j ∈ S, m j * X i j
  let p := ∑ j ∈ S, ∑ k ∈ S, m j*m k*X j k
  have hpoly (t : ℝ) : 0 ≤ p * (t*t) + (-2*r) * t + X i i := by
    let w := fun j => (if j = i then (1:ℝ) else 0) - t*m j
    have row (f : I → ℝ) : (∑ j ∈ S, w j * f j) = f i - t * ∑ j ∈ S, m j * f j := by
      simp only [w,sub_mul,ite_mul,one_mul,zero_mul,mul_assoc,Finset.sum_sub_distrib,
        Finset.sum_ite_eq',if_pos hi,Finset.mul_sum]
    have h : 0 ≤ ∑ j ∈ S, w j * (∑ k ∈ S, w k * X j k) := by
      simpa only [Finset.mul_sum,mul_assoc] using hp w
    rw [row] at h
    simp_rw [row] at h
    have hsum : (∑ j ∈ S, m j * (X j i - t * ∑ k ∈ S, m k * X j k)) = r - t*p := by
      unfold r p
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hs j i, mul_sub]
      congr 1
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm (m j) t,mul_assoc (m j)]
    rw [hsum] at h
    change 0 ≤ X i i - t*r - t*(r - t*p) at h
    linarith only [h]
  have h := discrim_le_zero hpoly
  unfold discrim at h
  change r^2 ≤ X i i * p
  linarith only [h]

open Lens Smooth Collision
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem planeAvg_sq_total {M : ℝ} (hs : HasSum (fun i => d.a i^2*d.planeAvg i) M) (i : Unit ⊕ ι) :
    d.planeAvg i ^ 2 ≤ d.X i i * M := by
  have hi : ∀ j k, Integrable (d.Xfield j k) (angle.prod volume) :=
    fun j k => (plane_projection (d.g j) (d.g k)).1
  have ht := d.planeAvg_sum i
  unfold HasSum at ht
  apply le_of_tendsto (ht.pow 2)
  filter_upwards [eventually_ge_atTop ({i} : Finset (Unit ⊕ ι))] with S hS
  have h : (∑ j ∈ S, ∑ k ∈ S, d.a j^2 * d.a k^2 * d.X j k) ≤ M := by
    rw [← hs.tsum_eq]
    refine le_trans ?_ (hs.summable.sum_le_tsum S (fun j _ =>
      mul_nonneg (sq_nonneg _) (d.planeAvg_nonneg _)))
    refine Finset.sum_le_sum fun j _ => ?_
    have hrow := d.planeAvg_sum j
    rw [← hrow.tsum_eq]
    simp only [mul_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow.summable.sum_le_tsum S (fun k _ =>
      mul_nonneg (sq_nonneg _) (d.X_nonneg _ _))) (sq_nonneg _)
  exact (finite_row_cs d.X (fun j => d.a j^2) S d.X_symm (d.X_psd hi S) i
    (hS (Finset.mem_singleton_self _))).trans (mul_le_mul_of_nonneg_left h (d.X_nonneg i i))

theorem planeAvg_sq_le (ho : OptimalPlane F) (i : Unit ⊕ ι) :
    d.planeAvg i ^ 2 ≤ d.X i i * Free.purity F := by
  obtain ⟨M,hs,hp⟩ := d.avgSum ho
  exact (d.planeAvg_sq_total hs i).trans (mul_le_mul_of_nonneg_left hp (d.X_nonneg i i))

end Strichartz.Free.Decomposition
