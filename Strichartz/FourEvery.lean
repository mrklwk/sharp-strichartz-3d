module

public import Strichartz.LineMixed
import all Strichartz.LineMixed
public import Strichartz.FourTurnSupport
import all Strichartz.FourTurnSupport
public import Strichartz.FourBlockLowBack
import all Strichartz.FourBlockLowBack
public import Strichartz.FourCurveSum
import all Strichartz.FourCurveSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Full four-coordinate defect, including the Cartesian line variation. -/
noncomputable section
open Finset
namespace Strichartz.Free.Stability.Hermite.Four

theorem degree_bound {g : Index → ℂ} (hg : clean g) (n : ℕ) (hn : 3 ≤ n) :
    3/4*‖g (0,0)‖^2*(‖g (n,0)‖^2 + ‖g (0,n)‖^2) ≤
      ∑ b ∈ range (n+1), comp (turn g) (n-b,b) := by
  let F := fun b => square (turn g) (n-b) b
  have e₀ (b : ℕ) : F b (0,0) = g (0,0)*turn g (n-b,b) := by
    simp only [F,square,other,Nat.sub_zero,turn_zero]
  have e₁ (b : ℕ) : F b (n-b,b) = g (0,0)*turn g (n-b,b) := by
    simp only [F,square,other,Nat.sub_self,turn_zero,mul_comm]
  have h : 3/8*(pureRot n (fun b => F b (0,0)) + pureRot n (fun b => F b (n-b,b))) ≤
      ∑ b ∈ range (n+1), comp (turn g) (n-b,b) := by
    rcases lt_or_ge n 5 with hl|hl
    · refine low_gram_defect n hn (by omega) F _ _ _ _ (short_interior hg n hn (by omega))
        (fun b hb => (e₀ b).trans (turn_short hg n hn (by omega) b hb _))
        (fun b hb => (e₁ b).trans (turn_short hg n hn (by omega) b hb _))
    have hs := gram_defect n hl F (fun b hb =>
      square_low hg (n-b) b (by rw [Nat.sub_add_cancel (mem_range_succ_iff.mp hb)]; omega))
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by unfold pureRot; positivity)) hs
  simp only [e₀,e₁,pure_turn] at h
  linarith only [h]

theorem total_bound {g : Index → ℂ} (hg : clean g) {s D : ℝ}
    (hs : HasSum (fun n : ℕ => ‖g (n+3,0)‖^2 + ‖g (0,n+3)‖^2) s)
    (hd : HasSum (comp (turn g)) D) : 3/4*‖g (0,0)‖^2*s ≤ D := by
  apply sum_by_degree hd (hs.mul_left (3/4*‖g (0,0)‖^2)) _ (fun n => degree_bound hg (n+3) (by omega))
  intro i
  rw [comp,← residual_norm i]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Strichartz.Free.Stability.Hermite.Four

namespace Strichartz.Free.Decomposition
open Gauss Stability.Hermite.Four
variable {F : H} {ι : Type} (d : Decomposition F ι) {a : ℂ} {p : LineH}

theorem four_projection (hp : d.BestLine a p) (hu : 0 < d.miss p) :
    d.FourProjection p := by
  intro z hz hz'
  obtain ⟨c,hg,h₀,hs⟩ := d.curve_cartesian hp hu z hz hz'
  have hh := total_bound hg hs (actual_sum hp.1.2.1 c (d.planeCurve p z))
  rw [h₀,← mul_assoc] at hh
  exact hh

end Strichartz.Free.Decomposition
