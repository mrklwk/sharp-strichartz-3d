module

public import Strichartz.StabilityNearest
import all Strichartz.StabilityNearest
public import Strichartz.TwoRows41
import all Strichartz.TwoRows41

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The normalized Gaussian subtraction used by the two-row argument. -/
noncomputable section
open scoped InnerProductSpace
namespace Strichartz.Free.Stability
open Gauss

def Attainable41 (d m : ℝ) : Prop :=
  ∃ (g : PlaneH) (a : ℂ) (G : PlaneH), ‖g‖ = 1 ∧ Width a G ∧
    below g (overlap g G) ∧ D g = d ∧ overlap g G = m

theorem attainable_move41 {g G : PlaneH} {a : ℂ}
    (hg : ‖g‖ = 1) (hG : Width a G) (hb : below g (overlap g G))
    (hm : overlap g G ≤ 33/50) :
    TwoRows.Move Attainable41 (D g) (overlap g G) (moment g G) (‖mix g G‖^2) := by
  intro t ht ht₁
  have he := move_norm hg hG.1 ht.le
  have hlow : 1-2*t ≤ ‖move g G t‖^2 := by
    linarith only [he,mul_le_mul_of_nonneg_left (overlap_le hg hG.1) ht.le,
      mul_nonneg (sq_nonneg t) (show 0 ≤ overlap g G from sq_nonneg _)]
  have hn : 0 < ‖move g G t‖ := by
    nlinarith only [hlow,ht₁,norm_nonneg (move g G t)]
  obtain ⟨a',G',hG',hb'⟩ := attained (unit (move g G t)) (unit_norm hn)
  have h₁ : ‖⟪g,G'⟫_ℂ‖ ≤ 813/1000 := by
    have hh := (hb hG').trans hm
    unfold overlap at hh
    nlinarith only [hh]
  have h₂ : ‖⟪part g G,G'⟫_ℂ‖ ≤ 1 := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [hG'.1,mul_one]
    exact part_bound hg hG.1
  have h₃ : ‖⟪move g G t,G'⟫_ℂ‖ ≤ 813/1000+t := by
    rw [move,inner_sub_left,inner_smul_left]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg ht.le]
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ ht.le]
  refine ⟨D (unit (move g G t)),overlap (unit (move g G t)) G',
    ⟨_,a',G',unit_norm hn,hG',hb',rfl,rfl⟩,?_,?_⟩
  · rw [← he,unit_D hn,move_D hG ht.le]
  · rw [← he]
    have hi : overlap (unit (move g G t)) G' * ‖move g G t‖^2 =
        ‖⟪move g G t,G'⟫_ℂ‖^2 := by
      rw [overlap,unit,inner_smul_left,norm_mul,Complex.norm_conj,norm_inv,
        Complex.norm_real,Real.norm_of_nonneg hn.le,mul_pow,inv_pow]
      field_simp
    rw [hi]
    exact pow_le_pow_left₀ (norm_nonneg _) h₃ 2

end Strichartz.Free.Stability
