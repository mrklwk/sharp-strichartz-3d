module

public import Strichartz.RadialAssembly30Symmetry
import all Strichartz.RadialAssembly30Symmetry

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Reduction of actual closest Gaussians to the pure ordered geometry,
including the original input and its whole Schmidt decomposition. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
namespace ProductSymmetry
open RadialCovariance

theorem normalize_plane (κ τ : ℝ) (flip : Bool) :
    (normalize κ τ flip).plane=normalizer κ τ flip := by cases flip <;> rfl

theorem normalize_line (κ τ : ℝ) (flip : Bool) :
    (normalize κ τ flip).line=normalizer κ τ flip := by cases flip <;> rfl

end ProductSymmetry
namespace Decomposition
open Gauss RadialCovariance
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem normalized_best_pair {a b : ℂ} {g : PlaneH} {p : LineH}
    (hg : d.BestPlane a g) (hp : d.BestLine b p) :
    ∃ (y q : R3) (κ τ : ℝ) (flip : Bool) (r s : ℝ),0<s ∧ s≤r ∧
      let S := (ProductSymmetry.weyl y q).trans (ProductSymmetry.normalize κ τ flip)
      (d.mapSymmetry S).BestPlane (r:ℂ) (S.plane g) ∧
      (d.mapSymmetry S).BestLine (s:ℂ) (S.line p) ∧
      Pure (r:ℂ) (S.plane g) ∧ Pure (s:ℂ) (S.line p) := by
  obtain ⟨y,q,κ,τ,flip,r,s,hs,hsr,hG,hP⟩ := normalized_pair hg.1 hp.1
  let S := (ProductSymmetry.weyl y q).trans (ProductSymmetry.normalize κ τ flip)
  have heP : S.plane=(ProductSymmetry.weyl y q).plane.trans (normalizer κ τ flip) := by
    change (ProductSymmetry.weyl y q).plane.trans (ProductSymmetry.normalize κ τ flip).plane=_
    rw [ProductSymmetry.normalize_plane]
  have heL : S.line=(ProductSymmetry.weyl y q).line.trans (normalizer κ τ flip) := by
    change (ProductSymmetry.weyl y q).line.trans (ProductSymmetry.normalize κ τ flip).line=_
    rw [ProductSymmetry.normalize_line]
  have hg' : Pure (r:ℂ) (S.plane g) := by rw [heP]; exact hG
  have hp' : Pure (s:ℂ) (S.line p) := by rw [heL]; exact hP
  refine ⟨y,q,κ,τ,flip,r,s,hs,hsr,?_,?_,hg',hp'⟩
  · apply d.mapSymmetry_bestPlane S hg (hg'.width (hs.trans_le hsr) (by rw [S.plane.norm_map,hg.1.1]))
    intro c f hf
    obtain ⟨a,ha⟩ := normalizer_plane_symm_width hf κ τ flip
    rw [heP]
    exact ⟨a,width_weyl_symm ha y.ofLp.1 q.ofLp.1⟩
  · apply d.mapSymmetry_bestLine S hp (hp'.width hs (by rw [S.line.norm_map,hp.1.1]))
    intro c f hf
    obtain ⟨a,ha⟩ := normalizer_line_symm_width hf κ τ flip
    rw [heL]
    exact ⟨a,width_weyl_symm ha y.ofLp.2 q.ofLp.2⟩

end Decomposition
namespace Gauss
open RadialCovariance

/-- The normalized scalar task keeps the actual decomposition and best tests.
Its hypotheses contain precisely the parameter ranges used by the radial boxes. -/
def PureOrderedRadialBounds :=
  ∀ {F : H} {ι : Type} [Countable ι] [Nonempty ι] (d : Decomposition F ι)
    {r s : ℝ} {g : PlaneH} {p : LineH},d.BestPlane (r:ℂ) g → d.BestLine (s:ℂ) p →
      Pure (r:ℂ) g → Pure (s:ℂ) p → 0<s → s≤r →
      59/200<d.t → d.t<281/500 → d.miss p<39/250 → d.RadialRectangle g (d.miss p)

theorem radialTimeBounds_of_pureOrdered
    (hc : ∀κ,(ProductSymmetry.chirp κ).ArcTransport)
    (ht : ∀τ,(ProductSymmetry.timeShift τ).ArcTransport)
    (hw : ∀y q,(ProductSymmetry.weyl y q).ArcTransport)
    (h : PureOrderedRadialBounds) : RadialTimeBounds := by
  intro F ι hi hn d a b g p hg hp _ htl htu _ _ hu
  obtain ⟨y,q,κ,τ,flip,r,s,hs,hsr,hg',hp',hG,hP⟩ := d.normalized_best_pair hg hp
  let S := (ProductSymmetry.weyl y q).trans (ProductSymmetry.normalize κ τ flip)
  have hB := h (d.mapSymmetry S) hg' hp' hG hP hs hsr htl htu (by
    rw [d.mapSymmetry_miss];exact hu)
  rw [d.mapSymmetry_miss] at hB
  exact d.radialRectangle_of_map S
    (ProductSymmetry.SharedWidthInverse.trans (ProductSymmetry.sharedWidthInverse_weyl y q) (ProductSymmetry.sharedWidthInverse_normalize κ τ flip))
    ((hw y q).trans (ProductSymmetry.ArcTransport.normalize hc ht κ τ flip)) hB

end Gauss
end Strichartz.Free
