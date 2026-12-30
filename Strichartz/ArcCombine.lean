module

public import Strichartz.ArcParam
import all Strichartz.ArcParam

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Simultaneous use of the centering, quadratic and product estimates.
Here c₁ and c₂ are the coefficients before doubling, and the factor
.805 is already included in c₄. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Free.Decomposition
open Variational SmoothMax Lens TwoArcs Affine
variable {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
  {n : ℕ} {r : TwoArcs.Data} {I : Set ℝ}

def arcPlane (r : TwoArcs.Data) (I : Set ℝ) :=
  TwoArcs.α*2*r.c₁*(r.q₁-r.q₀)*(∫ t in I, d.P₄ t)
def arcLine (r : TwoArcs.Data) (I : Set ℝ) :=
  TwoArcs.α*(r.q₀⁻¹^2-r.q₁⁻¹^2)*(r.c₃*(∫ t in Iᶜ, d.P₆ t) +
    r.c₄*(∫ t in Iᶜ, Extract.slice d.lineCube t / constant))

def Centered (r : TwoArcs.Data) (I : Set ℝ) :=
  r.c₀*J d.G + Schmidt.cross volume (U d.G) (U d.R) ≤
    value J*(TwoArcs.α*(2*r.q₁*(r.c₁*d.headPlane+r.c₂*d.mixedPlane) +
      r.q₀⁻¹^2*(r.c₃*(1-d.gap₆)+r.c₄*(1-d.gapG))) - d.arcLine r I - d.arcPlane r I)

omit [Countable ι] [Nonempty ι] in
theorem scaled_product :
    J d.G ≤ (269/375*d.headPlane + (1-d.gapG)/3)*value J := by
  have hp : 0 ≤ d.headPlane := d.X_nonneg _ _
  linarith only [d.product_gaps,mul_le_mul_of_nonneg_right d.gapG_le law.value_pos.le,
    mul_nonneg hp law.value_pos.le]

set_option maxHeartbeats 2800000 in
theorem combined (h : LateMaximum n F) (hr : r.Admissible d.t) (hi : d.Centered r I)
    {y : ℝ} (hy : 0 < y) (he : y^3 = Schmidt.w d.t) :
    r.sixth d.t*d.gap₆ + r.tenth d.t*d.gapG + r.amp d.t*(d.arcLine r I+d.arcPlane r I) <
      obj (r.base d.t y) (r.plane d.t) (r.mixed d.t) (1-d.headPlane) d.mixedPlane := by
  have hb : d.first⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ d.first_pos]
    nlinarith only [d.first_pos,(d.late_concentration h).1]
  have hd : ⟪F,d.G⟫_ℝ = d.first := d.direction_pair (.inl ())
  have hu := signed_margin d.unit h.2.2.2.2 d.G_unit hr.support hr.pos hr.slope
    (inv_nonneg.mpr d.first_pos.le) hb hy (he.trans d.first_scale.symm)
    (by rw [hd,inv_mul_cancel₀ d.first_pos.ne'])
  rw [d.first_scale,d.joint_split r.a r.β r.k] at hu
  have hm := mul_le_mul_of_nonneg_left hi hr.amp
  have hp := mul_le_mul_of_nonneg_left d.scaled_product hr.coef
  have hq := d.quadratic_scaled r.k hr.weight
  apply lt_of_mul_lt_mul_left _ law.value_pos.le
  unfold obj Data.base Data.plane Data.sixth Data.tenth Data.mixed
  unfold Centered at hm
  unfold Data.coef at hp ⊢
  unfold Data.amp at hp hm ⊢
  unfold TwoArcs.α at hm ⊢
  linarith only [hu,hp,hq,hm]

end Strichartz.Free.Decomposition
