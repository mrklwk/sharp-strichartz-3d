module

public import Strichartz.MedDots
import all Strichartz.MedDots
public import Strichartz.MedSweep
import all Strichartz.MedSweep

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The certificate applies to every real combination of the columns. -/
noncomputable section
namespace Strichartz.Med
open Finset Free.Stability.Hermite

theorem gram_bound (a b e : ℕ) (X : ℕ → Grid a b)
    (hn : ∀ r ∈ cols a b, norm2 a b (X r) ≤ 2^62)
    (hs : sweep (min a b+1) (store (min a b+1) (gram a b e X)).get = true)
    (u : ℕ → ℝ) :
    ∑ i ∈ box a b, (∑ r ∈ cols a b, ((gridAt a b (X r) i.1 i.2).toInt:ℝ) * u r)^2 ≤
      ((scale:ℝ)-e)^2 * ∑ r ∈ cols a b, u r^2 := by
  rw [store_eq] at hs
  have he : ∀ i ∈ cols a b, ∀ j ∈ cols a b, gram a b e X i j = gram a b e X j i := by
    intro i hi j hj
    rw [gram,gram,dot_exact _ _ (hn i hi) (hn j hj),dot_exact _ _ (hn j hj) (hn i hi)]
    simp only [eq_comm (a:=i) (b:=j),mul_comm]
  have h := sweep_sound _ _ he hs u
  have hd (r : ℕ) (hr : r ∈ cols a b) :
      ∑ t ∈ cols a b, ((dot a b (X r) (X t)).toInt:ℝ)*u r*u t =
      ∑ i ∈ box a b, ((cell (X r) i:ℝ)*u r) *
        (∑ t ∈ cols a b, (cell (X t) i:ℝ)*u t) := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=box a b)]
    refine sum_congr rfl fun t ht => ?_
    rw [dot_exact _ _ (hn r hr) (hn t ht),Int.cast_sum,sum_mul,sum_mul]
    exact sum_congr rfl fun i _ => by rw [Int.cast_mul];ring
  have hd' : ∑ r ∈ cols a b, ∑ t ∈ cols a b, ((dot a b (X r) (X t)).toInt:ℝ)*u r*u t =
      ∑ i ∈ box a b, (∑ r ∈ cols a b, ((gridAt a b (X r) i.1 i.2).toInt:ℝ)*u r)^2 := by
    rw [sum_congr rfl hd,sum_comm]
    simp only [← sum_mul,cell,sq]
  have hm : ∑ r ∈ cols a b, ∑ t ∈ cols a b,
      (↑(if r=t then ((scale-e:ℤ)^2) else 0):ℝ)*u r*u t =
      ((scale:ℝ)-e)^2 * ∑ r ∈ cols a b, u r^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_eq_single_of_mem r hr]
    · simp [sq,mul_assoc]
    intro t _ ht
    simp [Ne.symm ht]
  change 0 ≤ ∑ r ∈ cols a b, ∑ t ∈ cols a b, (gram a b e X r t:ℝ)*u r*u t at h
  simp only [gram,Int.cast_sub,sub_mul,sum_sub_distrib] at h
  rw [hm,hd'] at h
  exact sub_nonneg.mp h

end Strichartz.Med
