module

public import Strichartz.LeaderGlobal
import all Strichartz.LeaderGlobal

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The leading Schmidt weight exceeds 19/25

The proof uses the two projections of the free Schmidt remainder at each
time. Subtracting both constant components reduces the linear term to
the variance of the line density, bounded by its third moment. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace ComplexConjugate Classical
namespace Strichartz.Free
open Lens Variational SmoothMax Extract
namespace Decomposition
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)

set_option maxHeartbeats 1000000 in
theorem center_bound [Nonempty ι] : d.centerEstimate := by
  let v := d.v o₁
  let W := separatedInput (lineSquare v) v
  have hv : ‖v‖ = 1 := d.line.norm_eq_one _
  have hu : ‖W‖ = 1 := by unfold W; rw [factor_norm,lineSquare_norm,hv,one_mul,one_mul]
  obtain ⟨iw,ew⟩ := slice_full W
  obtain ⟨ig,eg⟩ := slice_full d.G
  obtain ⟨ip,ep⟩ := d.free_fourth o₁
  obtain ⟨iq,eq⟩ := d.remainder_plane
  obtain ⟨im,em⟩ := d.free_sixth o₁
  rw [if_pos rfl] at em
  have ij := Center.deriv_integrable d.G d.R
  have hq : 0 ≤ d.mixedPlane := le_trans (integral_nonneg (fun _ => by
    unfold planeDensity; positivity)) eq
  have hl := ((ig.const_mul (17/10)).add ij.integral_prod_left).const_mul 3
  have hp := ip.integral_prod_left.const_mul (3397/1000)
  have hx := iq.integral_prod_left.const_mul (516/10000)
  have hm := im.integral_prod_left.const_mul (7047/10000)
  have hw := (iw.const_mul (2*√3)).const_mul (9987/10000)
  have hh := integral_mono_ae hl ((((hp.add hx).add hm).add hw).const_mul Center.C)
    (by
      filter_upwards [(finite d.G).prod_right_ae,ij.prod_right_ae,ip.prod_right_ae,
        iq.prod_right_ae,im.prod_right_ae] with t hit hjt hpt hqt hmt
      have h := Center.slice_bound d t hit hjt hpt hqt hmt
      rw [Center.mean_eq,mul_pow,Center.c_cube] at h
      simp only [Pi.add_apply,W,slice_cube]
      exact h)
  rw [integral_const_mul, integral_add' (ig.const_mul _) ij.integral_prod_left,
      integral_const_mul, eg, ← integral_prod _ ij, integral_const_mul,
      integral_add' ((hp.add hx).add hm) hw, integral_add' (hp.add hx) hm, integral_add' hp hx,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, ← integral_prod _ ip, ← integral_prod _ iq, ← integral_prod _ im, ew] at hh
  exact Center.finish ep eq em (law.le_value hu) (d.X_nonneg _ _) hq hh

theorem leader (h : LateMaximum n F) : 19/25 < d.first^2 ∧ d.t < 281/500 := by
  by_cases hi : Nonempty ι
  · exact d.center_only h d.center_bound
  · haveI : IsEmpty ι := not_nonempty_iff.mp hi
    have hh := d.tail_mass.unique hasSum_empty
    have hl : 19/25 < d.first^2 := by linarith only [hh]
    exact ⟨hl,d.small_ratio hl⟩

end Decomposition
end Strichartz.Free
