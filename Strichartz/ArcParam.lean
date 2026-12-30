module

public import Strichartz.ReplaceFinish
import all Strichartz.ReplaceFinish
public import Strichartz.LineScalarFlow
import all Strichartz.LineScalarFlow
public import Strichartz.ArcScaled
import all Strichartz.ArcScaled

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The Gaussian normalization of the tenth moment is needed for the
local radial estimates. It differs from normalization by the supremum. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
open Variational SmoothMax Lens
namespace Decomposition
variable {F : H} {ι : Type} (d : Decomposition F ι)
local notation "o₁" => (Sum.inl () : Unit ⊕ ι)
def gapG := 1-J d.lineCube/constant

theorem gapG_le : d.gapG ≤ d.gap₁₀ := by
  have h : 1-d.gap₁₀ = J d.lineCube/value J :=
    (eq_div_iff law.value_pos.ne').mpr d.cube_gap.symm
  unfold gapG
  linarith only [h,div_le_div_of_nonneg_left (Variational.nonneg d.lineCube)
    constant_pos gaussian_le_value]

theorem below_square {a : ℂ} {p : LineH} (hp : d.BestLine a p) :
    Stability.below (lineSquare (d.v o₁)) ((1-d.miss p)^2) := by
  intro b G hG
  obtain ⟨u,v,hu,hv,rfl⟩ := Stability.plane_lift hG
  rw [Stability.overlap,lineSquare,Cube.inner_pair,norm_mul,miss,sub_sub_cancel]
  apply pow_le_pow_left₀ (by positivity)
  rw [sq]
  exact mul_le_mul (hp.2.2 hu) (hp.2.2 hv) (norm_nonneg _) (norm_nonneg _)

theorem gap_big_miss {a : ℂ} {p : LineH} (hp : d.BestLine a p) (hl : 39/250 ≤ d.miss p)
    (ht : ¬Stability.Exception) : 1/20 ≤ d.gap₁₀ :=
  d.line_mixed_large hl (sub_le_self _ (sq_nonneg _)) ht (d.below_square hp)

theorem gaussian_ceiling : 1-d.gapG ≤ 269/250*(1-Stability.D (lineSquare (d.v o₁))) := by
  have hc : 232379/1000000 ≤ constant := by
    apply (sq_le_sq₀ (by norm_num) constant_pos.le).mp
    rw [constant,mul_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3/5),
      show (3/2:ℝ)*↑(2:ℕ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
    norm_num
  have hh : 0 ≤ J d.lineCube := Variational.nonneg _
  have he := d.square_gap
  rw [mul_assoc,mul_comm (value J),← d.cube_gap] at he
  rw [gapG,sub_sub_cancel,div_le_iff₀ constant_pos]
  have hn : 0 ≤ 1-Stability.D (lineSquare (d.v o₁)) := by linarith only [he,hh]
  linarith only [he,hh,mul_le_mul_of_nonneg_right hc hn]

end Decomposition
namespace TwoArcs

structure Data where
  a : ℝ
  β : ℝ
  C : ℝ
  σ : ℝ
  k : ℝ
  p : ℝ
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  c₄ : ℝ
  q₀ : ℝ
  q₁ : ℝ

def α : ℝ := 112867/300000
namespace Data
open Schmidt.Joint
variable (r : Data)
def amp (t : ℝ) := A r.a t r.k
def coef (t : ℝ) := Q r.a r.β t r.k + (17/10-r.c₀)*r.amp t
def plane (t : ℝ) := (269/375)*r.coef t +
  α*(r.amp t*r.q₁*2*r.c₁+2*r.p*r.k^2)
def mixed (t : ℝ) := α*(r.amp t*r.q₁*2*r.c₂+2*r.p*t^2)
def sixth (t : ℝ) := α*(r.amp t*r.q₀⁻¹^2*r.c₃+r.p⁻¹^2*r.k^2)
def tenth (t : ℝ) := r.coef t/3 + α*r.amp t*r.q₀⁻¹^2*r.c₄
def base (t y : ℝ) := r.plane t + r.sixth t + r.tenth t +
  α*r.p⁻¹^2*t^2/3 - 999999/1000000*y*r.C

structure Admissible (t : ℝ) : Prop where
  support : SupportingLine r.a r.β r.C r.σ
  pos : 0 < r.C
  slope : 3*r.σ ≤ 10*r.C
  weight : 0 < r.p
  amp : 0 ≤ r.amp t
  coef : 0 ≤ r.coef t
  mixed : 0 ≤ r.mixed t
  sixth : 0 ≤ r.sixth t
  tenth : 0 ≤ r.tenth t

end Data
end TwoArcs
end Strichartz.Free
