module

public import Strichartz.RadialAssembly30TimeCertificate
import all Strichartz.RadialAssembly30TimeCertificate

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section
open Real
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeCertificate
open TwoArcs ArcBounds
variable (c : TimeCertificate)

def root : ℝ := positiveCubeRoot c.midpoint
def lineProfile (hc : c.check=true) : ArcBounds.Profile := c.line.profile (c.checks hc).2.1
def planeProfile (hc : c.check=true) : ArcBounds.Profile := c.plane.profile (c.checks hc).2.2.1

theorem root_mem (hc : c.check=true) : c.midpointRoot.Contains c.root := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,hlsq,hu,husq,_⟩
  apply Interval.Contains.cube_root (y:=c.root)
    (by convert Interval.point_mem (1+c.midpoint^2) using 1 <;> push_cast <;> ring)
    (positiveCubeRoot_pos _).le (positiveCubeRoot_cube _) hl.le hlsq hu husq

theorem rootSlope_mem (hc : c.check=true) : c.rootSlope.Contains (2*(c.midpoint:ℝ)/(3*c.root^2)) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hd⟩
  have hh := (Interval.point_mem (2*c.midpoint)).div
    ((Interval.point_mem 3).mul ((c.root_mem hc).pow 2)) (Or.inl hd)
  convert hh using 1 <;> push_cast <;> rfl

theorem line_intercept_mem (hc : c.check=true) :
    c.line.intercept.Contains ((c.lineProfile hc).I 0 lineMax) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,hl,hh,_⟩
  have h := c.line.intercept_mem (c.checks hc).2.1
  simpa only [hl,hh,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat,lineMax,lineProfile] using h

theorem line_gradient_mem (hc : c.check=true) :
    c.line.gradient.Contains ((c.lineProfile hc).J 0 lineMax) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,hl,hh,_⟩
  have h := c.line.gradient_mem (c.checks hc).2.1
  simpa only [hl,hh,Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat,lineMax,lineProfile] using h

theorem plane_intercept_mem (hc : c.check=true) :
    c.plane.intercept.Contains ((c.planeProfile hc).I (planeMin c.upper) planeMax) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,_,_,hl,hh,_⟩
  have h := c.plane.intercept_mem (c.checks hc).2.2.1
  rw [hl,hh] at h
  convert h using 1 <;> unfold planeMin planeMax <;> push_cast <;> rfl

theorem plane_gradient_mem (hc : c.check=true) :
    c.plane.gradient.Contains ((c.planeProfile hc).J (planeMin c.upper) planeMax) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,_,_,hl,hh,_⟩
  have h := c.plane.gradient_mem (c.checks hc).2.2.1
  rw [hl,hh] at h
  convert h using 1 <;> unfold planeMin planeMax <;> push_cast <;> rfl

theorem overlap_mem (hc : c.check=true) : c.overlap.bound.Contains (sumLimit c.upper) := by
  rcases (c.checks hc).1 with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩
  have h := c.overlap.bound_mem (c.checks hc).2.2.2.1
  simpa only [he] using h

set_option maxHeartbeats 900000 in
theorem atoms_sound (hc : c.check=true) :
    ∀i,(c.atoms i).Contains (TimeExpr.values c.row.real c.midpoint c.halfWidth c.root c.k
      (sumLimit c.upper) ((c.lineProfile hc).I 0 lineMax)
      ((c.planeProfile hc).I (planeMin c.upper) planeMax)
      ((c.lineProfile hc).J 0 lineMax) ((c.planeProfile hc).J (planeMin c.upper) planeMax) c.EL c.EP i) := by
  intro i
  rw [atoms,c.cache_eq hc]
  fin_cases i
  -- In the 24 entries, the two root bounds start at 12 and the
  -- overlap and four affine bounds start at 17.
  rotate_left 12
  · exact c.root_mem hc
  · exact c.rootSlope_mem hc
  rotate_left 3
  · exact c.overlap_mem hc
  · exact c.line_intercept_mem hc
  · exact c.plane_intercept_mem hc
  · exact c.line_gradient_mem hc
  · exact c.plane_gradient_mem hc
  all_goals
    cases hb : c.row.third <;>
      simp [computedAtoms,TimeExpr.values,RationalTimeRow.real,
        RationalTimeRow.coefficients,hb,Center.Coefficients.secondRow,
        Center.Coefficients.thirdRow,Interval.Contains,Interval.point]

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.TimeCertificate
