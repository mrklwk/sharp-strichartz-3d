module

public import Strichartz.OscConcentration
import all Strichartz.OscConcentration
public import Strichartz.OscVacuum
import all Strichartz.OscVacuum
public import Strichartz.OscMargin
import all Strichartz.OscMargin

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The exact Gaussian bound and rigidity at squared plane overlap 21/25.
A large best product forces a genuine three-dimensional Gaussian overlap. -/
noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace Topology ENNReal
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax

def StrongPlane (F : H) :=
  ∃ (a : ℂ) (p : PlaneH) (v : LineH), Width a p ∧ ‖v‖ = 1 ∧
    21/25 ≤ ‖⟪F,separatedInput p v⟫_ℂ‖^2

variable {F : H}

theorem StrongPlane.large (ho : StrongPlane F) : PlaneLarge F := by
  obtain ⟨a,p,v,hp,hv,h⟩ := ho
  exact ⟨a,p,v,hp,hv,lt_of_lt_of_le (by norm_num) h⟩

theorem StrongPlane.square (ho : StrongPlane F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) : SquareOverlap F := by
  by_contra hn
  obtain ⟨a,p,v,c,hp,ht⟩ := ho.large.attain hf
  have hu' := hp.le_of_best ht ho
  let w := Signed.Coordinates.standard hp.plane
  have h₁ := law.le_value hp.unit
  have h₂ := w.cost_upper hf hp ht (hp.vacuum_small hu' hn) (by norm_num) (by norm_num)
  let r := (c^2)^((3:ℝ)⁻¹)
  have hc : 0 < c := zero_lt_one.trans_le hp.lower
  have hu : c ≤ 2 := by nlinarith only [hp.upper]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^3 = c^2 := by
    simpa [r] using Real.rpow_inv_natCast_pow (n := 3) (sq_nonneg c) (by decide)
  have hl := signed_margin hf hd hp.unit Projection.support
    (by norm_num [Projection.A,Projection.β,Projection.C])
    (by norm_num [Projection.A,Projection.β,Projection.C,Projection.slope])
    hc.le hu hr hr' hp.pair
  have hw : 1 ≤ c^2 := by nlinarith only [hp.lower]
  have hb := mul_lt_mul_of_pos_right (Projection.improved_margin hw hu' hr') law.value_pos
  unfold Projection.upper at hb
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ Projection.β*(c^2)^2 by unfold Projection.β; positivity)
  linarith only [hl,hb,h₂,h₃]

theorem strong_plane_sharp (ho : StrongPlane F) (hf : ‖F‖ = 1)
    (hd : value J - J F ≤ value J/10^14) :
    J F ≤ constant ∧ (J F = constant ↔ Gaussian F) :=
  square_overlap_sharp hf (ho.square hf hd) hd

theorem strong_plane_optimizer (hf : ‖F‖ = 1) (he : J F = value J)
    (ho : StrongPlane F) : Gaussian F ∧
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  have := law.value_pos
  exact optimizer_eight_over_twenty_five hf he (ho.square hf (by rw [he,sub_self]; positivity))

theorem strong_plane_sequence {u : ℕ → H} (hu : ∀ n, ‖u n‖ = 1)
    (ht : Tendsto (fun n => J (u n)) atTop (𝓝 (value J)))
    (ho : ∃ᶠ n in atTop, StrongPlane (u n)) :
    best = ENNReal.ofReal (((1/2:ℝ)*(3/5:ℝ)^(3/2:ℝ))^(3/10:ℝ)) := by
  apply eight_over_twenty_five_constant hu ht
  intro h
  apply ho
  filter_upwards [h,near_eventually ht] with n hn hd hp
  exact hn (hp.square (hu n) hd)

end Strichartz.Free.Gauss
