module

public import Strichartz.ProjectFactorWidth
import all Strichartz.ProjectFactorWidth
public import Strichartz.ProjectFactorFock
import all Strichartz.ProjectFactorFock

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Reduction of the product alternative in §8.2

The free product bound and the distribution analysis are proved here.
The bridge from line data to the Fock and spectral formulas, and the
geometric coarea hypotheses, are separate inputs to the last implication.
-/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Gauss.Line
open Lens Variational SmoothMax Projection Projection.Model

/-- The recurrence for (2j choose j) / 4^j. -/
def weight : ℕ → ℝ
  | 0 => 1
  | j+1 => ((2*(j:ℝ)+1)/(2*(j:ℝ)+2))*weight j

theorem weight_half (j : ℕ) : weight (j+1) ≤ 1/2 := by
  induction j with
  | zero => norm_num [weight]
  | succ j ih =>
    rw [weight]
    apply (mul_le_mul_of_nonneg_left ih (by positivity)).trans
    exact mul_le_of_le_one_left (by norm_num) ((div_le_one (by positivity)).mpr (by linarith))

theorem spectral_bound {D : ℕ → ℝ} {s : ℝ}
    (hp : ∀ j, 0 ≤ D j) (hd : HasSum D 1)
    (he : HasSum (fun j => weight j*D j) s) :
    s ≤ (1 + D 0)/2 := by
  have ht := hd.add (hasSum_ite_eq 0 (D 0))
  have h : 2*s ≤ 1 + D 0 := by
    apply hasSum_le _ (he.mul_left 2) ht
    intro j
    cases j with
    | zero => simp [weight,two_mul]
    | succ j =>
      simp only [Nat.succ_ne_zero,if_false,add_zero]
      linarith only [mul_le_mul_of_nonneg_right (weight_half j) (hp (j+1))]
  linarith only [h]

/-- These are the outstanding identities for a line datum at width a.
A is scaled by 1/√b. The first identity gives the actual coherent overlaps,
and the two series are the Parseval and diagonal restriction identities. -/
structure Representation (a : ℂ) (v q : LineH) (σ : Measure ℂ)
    (A : ℂ → ℂ) (D : ℕ → ℝ) : Prop where
  entire : Differentiable ℂ A
  coherent : ∀ z, ∃ r : LineH, Width a r ∧ b*overlap A z = ‖⟪v,r⟫_ℂ‖^2
  mass : (∫ z, overlap A z ∂σ) = 1/b
  ground : D 0 = 2*b^2*(∫ z, (overlap A z)^2 ∂σ)
  positive : ∀ j, 0 ≤ D j
  total : HasSum D 1
  restriction : HasSum (fun j => weight j*D j) (tested v q)

variable {a : ℂ} {v q : LineH} {p : PlaneH} {F : H} {c : ℝ}

theorem from_representation {σ : Measure ℂ} {A : ℂ → ℂ} {D : ℕ → ℝ} {ρ : ℝ → ℝ}
    (hp : Width a p) (hq : Width a q) (hv : ‖v‖ = 1)
    (hh : ∀ r : LineH, Width a r → ‖⟪v,r⟫_ℂ‖^2 < 191/639)
    (hr : Representation a v q σ A D) (hg : Geometry σ A ρ) :
    D 0 < 468/1000 ∧ J (separatedInput p v) ≤ (834/1000)*value J := by
  have hb (z : ℂ) : overlap A z ≤ 1 := by
    obtain ⟨r,ht,he⟩ := hr.coherent z
    have h : b*overlap A z < b := he.trans_lt (hh _ ht)
    exact le_of_mul_le_mul_left (by simpa using h.le) (show 0 < b by norm_num [b])
  have hd := hr.ground.trans_lt (fock_bound hr.entire hb hr.mass hg)
  have hs := spectral_bound hr.positive hr.total hr.restriction
  exact ⟨hd, product_bound hp hq hv (by linarith only [hd,hs])⟩

/-- The large-product obstruction forces a fourth moment above .734
for every line Gaussian at the corresponding width. -/
theorem forced_fourth (hc : PlaneComponent F a p v c)
    (hj : (834/1000)*value J < J (separatedInput p v)) :
    (∃ q : LineH, Width a q) ∧
    ∀ q : LineH, Width a q → 734/1000 < tested v q :=
  ⟨exists_width hc.plane.2.1,fun _ hq =>
    lt_of_not_ge (fun ht => hj.not_ge (product_bound hc.plane hq hc.line ht))⟩

end Strichartz.Free.Gauss.Line

namespace Strichartz.Free.Gauss
open Lens Variational SmoothMax Line Projection.Model

theorem ProjectionObstruction.refined {F : H} (h : ProjectionObstruction F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℂ) (p : PlaneH) (v : LineH) (c : ℝ), PlaneComponent F a p v c ∧
    (∀ (b : ℂ) (r : PlaneH) (q : LineH), Width b r → ‖q‖ = 1 →
      ‖⟪F,separatedInput r q⟫_ℂ‖^2 < ‖⟪F,separatedInput p v⟫_ℂ‖^2 + ε) ∧
    (∀ q : LineH, Width a q → ‖⟪v,q⟫_ℂ‖^2 < 191/639) ∧
    (∃ q : LineH, Width a q) ∧
    ((∀ q : LineH, Width a q → 734/1000 < tested v q) ∨
      (Projection.coeff (468/1000)*(1-Projection.A*c^2)^2 + 511/1000*(c^2-1))*value J <
        square volume (U F) (U (separatedInput p v)) c Projection.A) := by
  obtain ⟨a,p,v,c,hc,ht,hh,hd⟩ := h ε hε
  exact ⟨a,p,v,c,hc,ht,hh,exists_width hc.plane.2.1,hd.imp_left fun hj => (forced_fourth hc hj).2⟩

end Strichartz.Free.Gauss
