module

public import Strichartz.PlaneMaximum
import all Strichartz.PlaneMaximum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Only exact maximizing plane components enter the two remaining
projection estimates. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax
variable {F : H} {n : ℕ}

def SmallLine (a : ℂ) (v : LineH) :=
  ∀ q : LineH, Width a q → ‖⟪v,q⟫_ℂ‖^2 < 191/639

def SignedPlane (F : H) (p : PlaneH) (v : LineH) (c : ℝ) :=
  square volume (U F) (U (separatedInput p v)) c Projection.A ≤
    (Projection.coeff (468/1000)*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1))*value J

def ExactFailure (F : H) :=
  ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c ∧
    BestPlane F p v ∧ SmallLine a v ∧
    ((∀ q : LineH, Width a q → 734/1000 < Line.tested v q) ∨ ¬ SignedPlane F p v c)

theorem PlaneLarge.failure (h : PlaneLarge F) (hm : LateMaximum n F)
    (hn : ¬ Large F) : ExactFailure F := by
  have hf := hm.1.1
  obtain ⟨a,p,v,c,hp,ht⟩ := h.attain hf
  refine ⟨a,p,v,c,hp,ht,fun _ hq => hp.line_bound hn hq,?_⟩
  apply Or.imp_left (a := (834/1000)*value J < J (separatedInput p v))
    (fun h => (Line.forced_fourth hp h).2)
  unfold SignedPlane
  let r := (c^2)^((3:ℝ)⁻¹)
  have hc : 0 < c := zero_lt_one.trans_le hp.lower
  have hu : c ≤ 2 := by nlinarith only [hp.upper]
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^3 = c^2 := by
    simpa [r] using Real.rpow_inv_natCast_pow (n := 3) (sq_nonneg c) (by decide)
  have hl := signed_margin hf hm.2.2.2.2 hp.unit Projection.support
    (by norm_num [Projection.A,Projection.β,Projection.C])
    (by norm_num [Projection.A,Projection.β,Projection.C,Projection.slope])
    hc.le hu hr hr' hp.pair
  have hw : 1 ≤ c^2 := by nlinarith only [hp.lower]
  have hb := mul_lt_mul_of_pos_right (Projection.projected_margin hw hp.upper.le hr') law.value_pos
  unfold Projection.upper at hb
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := hh
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ Projection.β*(c^2)^2 by unfold Projection.β; positivity)
  linarith only [hl,hb,h₂,h₃]

end Strichartz.Free.Gauss
