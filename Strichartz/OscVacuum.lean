module

public import Strichartz.SliceFinish
import all Strichartz.SliceFinish

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# Vacuum energy under a Gaussian overlap cap

The normalized Fock density has fixed mass. Its second moment is bounded
by its supremum times this mass. For a plane component with squared
overlap at least 21/25 the global cap 8/25 therefore gives a vacuum
energy bound of 16/21.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Projection Projection.Model

theorem Line.Fock.vacuum_of_cap {a : ℂ} {v : LineH}
    (ha : 0 < a.re) (hv : ‖v‖ = 1) {m : ℝ} (hm : 0 ≤ m)
    (ht : ∀ q : LineH, Width a q → ‖⟪v,q⟫_ℂ‖^2 ≤ m) :
    ‖vacuum ha v‖^2 ≤ 2*m := by
  let f := overlap (transform a v)
  have hb : 0 < b := by norm_num [b]
  have he : (∫ z, f z ∂area) = 1/b := unit_mass ha hv
  have hi : Integrable f area := by
    by_contra h
    rw [integral_undef h] at he
    exact (div_pos one_pos hb).ne he
  have hq : (∫ z, (f z)^2 ∂area) ≤ (m/b)*(1/b) := by
    by_cases h : Integrable (fun z => (f z)^2) area
    · rw [← he,← integral_const_mul]
      refine integral_mono h (hi.const_mul _) (fun z => ?_)
      have hd : f z ≤ m/b := (le_div_iff₀ hb).mpr (by
        rw [mul_comm,show b*f z = _ from coherent ha v z]
        exact ht _ (unit_width ha z))
      exact (sq (f z)).trans_le (mul_le_mul_of_nonneg_right hd (overlap_pos _ _))
    · rw [integral_undef h]
      positivity
  rw [ground ha]
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*b^2)).trans_eq ?_
  field_simp

variable {F : H} {a : ℂ} {p : PlaneH} {v : LineH} {c : ℝ}

theorem PlaneComponent.vacuum_small (h : PlaneComponent F a p v c)
    (hc : c^2 ≤ 25/21) (hn : ¬ SquareOverlap F) :
    ‖Line.Fock.vacuum h.plane.2.1 v‖^2 ≤ 16/21 := by
  refine (Line.Fock.vacuum_of_cap h.plane.2.1 h.line (m := 8/21) (by norm_num) ?_).trans
    (by norm_num)
  intro q hq
  have hb : ‖⟪F,separatedInput p q⟫_ℂ‖^2 < 8/25 :=
    lt_of_not_ge fun ht => hn ⟨_,h.plane.product hq,ht⟩
  rw [← h.tests,norm_mul,mul_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans h.lower)]
  exact (mul_le_mul_of_nonneg_left hb.le (sq_nonneg c)).trans (by linarith only [hc])

theorem PlaneComponent.le_of_best (h : PlaneComponent F a p v c) (hb : BestPlane F p v)
    (ho : ∃ (b : ℂ) (q : PlaneH) (u : LineH), Width b q ∧ ‖u‖ = 1 ∧
      21/25 ≤ ‖⟪F,separatedInput q u⟫_ℂ‖^2) : c^2 ≤ 25/21 := by
  obtain ⟨b,q,u,hq,hu,ht⟩ := ho
  have he := mul_le_mul_of_nonneg_left (ht.trans (hb b q u hq hu)) (sq_nonneg c)
  rw [h.scaled] at he
  linarith only [he]

end Strichartz.Free.Gauss
