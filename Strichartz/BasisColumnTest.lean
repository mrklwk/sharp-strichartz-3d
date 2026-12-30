module

public import Strichartz.BasisColumnInverse
import all Strichartz.BasisColumnInverse
public import Strichartz.BasisColumnOdd
import all Strichartz.BasisColumnOdd
public import Strichartz.BasisPolar
import all Strichartz.BasisPolar
public import Strichartz.BasisCollisionNorm
import all Strichartz.BasisCollisionNorm
public import Strichartz.BasisCollisionFrame
import all Strichartz.BasisCollisionFrame

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Each open collision test concerns the norm of the projection of one
specified vector of norm one. Odd difference degrees and the full ground
state require no tests. -/
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
namespace Strichartz.Free.Stability.Hermite
open ProductL2 Gauss

theorem W_unit {t k : Index} (hk : k ∈ box t.1 t.2) :
    ∑ i ∈ box t.1 t.2, W t i k ^ 2 = 1 := by
  simp only [box,mem_product,mem_range_succ_iff] at hk
  rw [box,sum_product]
  simp only [W,mul_pow,← mul_sum,← sum_mul]
  simp only [sq,R_orth _ _ _ hk.1,R_orth _ _ _ hk.2,if_true,
    mul_one]

theorem column_unit {e : Index → PlaneH} (he : Orthonormal ℂ e)
    {t k : Index} (hk : k ∈ box t.1 t.2) : ‖pairColumn e t k‖^2 = 1 := by
  have h (i : Index) (hi : i ∈ box t.1 t.2) :
      pairCoeff e (pairColumn e t k) t i = (W t i k : ℂ) := by
    rw [pairCoeff,pairColumn,inner_sum,sum_eq_single_of_mem i hi]
    · rw [inner_smul_right,inner_tensor,orthonormal_iff_ite.mp he,orthonormal_iff_ite.mp he,if_pos rfl,if_pos rfl,mul_one,mul_one]
    · intro j _ hj
      rw [inner_smul_right,inner_tensor,he.inner_eq_zero (Ne.symm hj),zero_mul,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← W_unit hk,Complex.ofReal_sum]
  have heq : (↑‖pairColumn e t k‖ : ℂ)^2 = ⟪pairColumn e t k,pairColumn e t k⟫_ℂ :=
    by rw [inner_self_eq_norm_sq_to_K]; rfl
  rw [heq,column_inner]
  exact sum_congr rfl fun i hi => by rw [h i hi,Complex.ofReal_pow,sq]

private theorem full_complement {v : PairH} (hv : ‖v‖^2 = 1) (h : ‖Q v‖^2 = 1) :
    Q v = v := by
  have he := Submodule.norm_sq_eq_add_norm_sq_starProjection v
    (Collision.sub (gaussianPair Plane₂))
  change ‖v‖^2 = _ + ‖Q v‖^2 at he
  have hz : (Collision.sub (gaussianPair Plane₂)).starProjection v = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he,hv,h]))
  rw [Q,Submodule.starProjection_orthogonal_val, hz,sub_zero]

def EvenColumns :=
  ∀ (a : ℂ) (p : PlaneH) (hp : Width a p) (t k : Index),
    0 < t.1+t.2 → k ∈ box t.1 t.2 → Even (k.1+k.2) →
    ‖Q (pairColumn (Signed.Coordinates.standard hp).polar t k)‖^2 =
      if k.1 = k.2 then (0:ℝ) else 1


theorem EvenColumns.action (h : EvenColumns) {a : ℂ} {p : PlaneH} (hp : Width a p)
    (t k : Index) (hk : k ∈ box t.1 t.2) :
    Q (pairColumn (Signed.Coordinates.standard hp).polar t k) =
      if k.1=k.2 then 0 else pairColumn (Signed.Coordinates.standard hp).polar t k := by
  let w := Signed.Coordinates.standard hp
  by_cases ht : 0 < t.1+t.2
  · rcases Nat.even_or_odd (k.1+k.2) with he | ho
    · have hn := h a p hp t k ht hk he
      split at hn
      · rename_i hs
        rw [if_pos hs]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
      · rename_i hs
        rw [if_neg hs]
        exact full_complement (column_unit w.polar_orth hk) hn
    · have hne : k.1 ≠ k.2 := by
        rw [Nat.odd_iff] at ho
        omega
      rw [if_neg hne,odd_column _ _ _ ho]
  · have ht' : t = (0,0) := Prod.ext (by change t.1 = 0; omega) (by change t.2 = 0; omega)
    subst t
    have hk' : k = (0,0) := by simpa [box] using hk
    subst k
    simp [pairColumn,box,W,R,K_first,other,Signed.Coordinates.polar_head,Q_gaussian hp]

theorem frames_of_even (h : EvenColumns) : Frames := by
  intro g G a hg hG hb ht
  let w := Signed.Coordinates.standard hG
  have hpos : 0 < overlap g G := lt_of_lt_of_le (by norm_num) ht
  refine frame_of_pairCoeff hG w.polar_orth w.polar_head
    (w.polar_support hb hpos) (w.polar_mass hg) ?_
  intro F
  exact collision_norm w.polar_tight F (fun t i hi =>
    projection_coeff F t i hi (h.action hG t))

end Strichartz.Free.Stability.Hermite
