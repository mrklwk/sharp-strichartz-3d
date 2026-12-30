module

public import Strichartz.SmoothPlaneWeight
import all Strichartz.SmoothPlaneWeight
public import Strichartz.SmoothAngleOverlap
import all Strichartz.SmoothAngleOverlap
public import Strichartz.SmoothAngle
import all Strichartz.SmoothAngle
public import Strichartz.SmoothSectionOsc
import all Strichartz.SmoothSectionOsc
public import Strichartz.SmoothDirection
import all Strichartz.SmoothDirection
public import Strichartz.SmoothTripleWeight
import all Strichartz.SmoothTripleWeight

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! # Exact tests with the unsmoothed Schmidt coefficients

The line and plane contractions bound the integrated angular weights at
each fixed scale. Positivity of the plane denominator follows from the
single-direction Euler test before the pair test divides by it.
-/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free.Decomposition
open Lens Smooth Variational
variable {F : H} {ι : Type} [Countable ι] (d : Decomposition F ι) {n : ℕ}

theorem exact_single (hm : SmoothMax.Maximizer J (A n) F)
    (hc : 0 < oscValue (A n F)) (i : Unit ⊕ ι) :
    4*√3*(π*oscValue (A n F))^3*d.a i^4 ≤ ((1+2*d.a i^2)/3)*(d.planeAvg i)^2 := by
  have hR : Measurable (compactify U (A n F)) := inverse_measurable (measurable_U _)
  have hF := spatial_finite (A n F)
  obtain ⟨iP,eP⟩ := d.smooth_plane_weight hR hF (plane_marginal d n) i
  obtain ⟨iV,eV⟩ := Smooth.lineW_single d.line d.mass hR hF (line_marginal d n) i
  have hv := direction_factor n (d.g i) (d.v i)
  have hs := angular_single hm hc (d.positive i) (d.planeAvg_nonneg i)
    hv (d.direction_pair i) (direction_plane n (d.g i)) (direction_line n (d.v i))
    iP eP iV eV
  exact hs.trans (mul_le_mul_of_nonneg_right (tripleMass_diag d.line d.mass i) (sq_nonneg _))

theorem exact_planeAvg_pos (hm : SmoothMax.Maximizer J (A n) F)
    (hc : 0 < oscValue (A n F)) (i : Unit ⊕ ι) : 0 < d.planeAvg i := by
  refine (d.planeAvg_nonneg i).lt_of_ne fun he => ?_
  have h := d.exact_single hm hc i
  rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
  have ha := d.positive i
  exact (not_lt_of_ge h) (by positivity)

theorem exact_pair (hm : SmoothMax.Maximizer J (A n) F)
    (hc : 0 < oscValue (A n F)) {i j : Unit ⊕ ι} (hij : i ≠ j) :
    4*√3*(π*oscValue (A n F))^3*(d.a i^2/d.planeAvg i + d.a j^2/d.planeAvg j)^2 ≤
      1+d.a i^2+d.a j^2 := by
  have hR : Measurable (compactify U (A n F)) := inverse_measurable (measurable_U _)
  have hF := spatial_finite (A n F)
  have hP := plane_marginal d n
  obtain ⟨iP,eP⟩ := d.smooth_plane_weight hR hF hP i
  obtain ⟨iQ,eQ⟩ := d.smooth_plane_weight hR hF hP j
  obtain ⟨iVW,eVW⟩ := Smooth.lineW_pair d.line d.mass hR hF (line_marginal d n) hij
  exact angular_pair hm hc (d.positive i) (d.exact_planeAvg_pos hm hc i)
    (d.positive j) (d.exact_planeAvg_pos hm hc j)
    (direction_factor n (d.g i) (d.v i)) (direction_factor n (d.g j) (d.v j))
    (d.direction_pair i) (d.direction_pair j)
    (direction_plane n (d.g i)) (direction_line n (d.v i))
    (direction_plane n (d.g j)) (direction_line n (d.v j))
    iP eP iQ eQ iVW eVW

end Strichartz.Free.Decomposition
