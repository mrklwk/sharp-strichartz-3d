module

public import Strichartz.SharpExtractProjection
import all Strichartz.SharpExtractProjection

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # The signed projection test on the normalized contraction

A weak line hit bound alone does not give a contradiction. The lower
bound forces one of two explicit failures, for the mass of the product
or for the signed square in the residual direction.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Projection

private theorem cube_gap {r c : ℝ} (h1 : 1 ≤ r) (h2 : r ≤ c) :
    3 * (c-r) ≤ c^3 - r^3 := by
  have hc := h1.trans h2
  have hq : 3 ≤ c^2 + c*r + r^2 := by
    linarith only [hc, h1, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h1),
      sq_nonneg (c-1), sq_nonneg (r-1)]
  linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h2)]

/-- We can use a rational upper bound on the cube root of 1000/639.
The polynomial difference decreases on this slightly larger interval. -/
theorem projected_margin {W r : ℝ} (hlo : 1 ≤ W) (hhi : W ≤ 1000/639)
    (hr : r^3 = W) : upper W (468/1000) (834/1000) < 999999/1000000*r*C := by
  have hr0 : 0 ≤ r := by
    by_contra! hn
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hn.le, hr, hlo]
  have hr1 : 1 ≤ r := by
    by_contra! hn
    have hq := mul_nonneg (sub_nonneg.mpr hn.le) (sq_nonneg r)
    have hq' := mul_nonneg (sub_nonneg.mpr hn.le) hr0
    linarith only [hr, hlo, hn, hq, hq']
  have hr2 : r ≤ 11611/10000 := by
    by_contra! hn
    have hq := cube_gap (show (1 : ℝ) ≤ 11611/10000 by norm_num) hn.le
    linarith only [hr, hhi, hq, hn]
  have hgap := cube_gap hr1 hr2
  have hs := pow_le_pow_left₀ hr0 hr2 6
  rw [← hr]
  unfold upper coeff C A β
  linarith only [hr2, hgap, hs]

end Strichartz.Projection

namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax
variable {F : H} {n : ℕ} {a : ℂ} {p : PlaneH} {v : LineH} {c : ℝ}

def ProjectionObstruction (F : H) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c ∧
    (∀ (b : ℂ) (r : PlaneH) (q : LineH), Width b r → ‖q‖ = 1 →
      ‖⟪F,separatedInput r q⟫_ℂ‖^2 < ‖⟪F,separatedInput p v⟫_ℂ‖^2 + ε) ∧
    (∀ q : LineH, Width a q → ‖⟪v,q⟫_ℂ‖^2 < 191/639) ∧
    ((834/1000)*value J < J (separatedInput p v) ∨
      (Projection.coeff (468/1000)*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1))*value J <
        square volume (U F) (U (separatedInput p v)) c Projection.A)

theorem PlaneLarge.obstruction (h : PlaneLarge F) (hm : LateMaximum n F)
    (hn : ¬ Large F) : ProjectionObstruction F := by
  have hf := hm.1.1
  intro ε hε
  obtain ⟨a,p,v,c,hp,ht⟩ := h.approx hf hε
  refine ⟨a,p,v,c,hp,ht,fun _ hq => hp.line_bound hn hq,?_⟩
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
