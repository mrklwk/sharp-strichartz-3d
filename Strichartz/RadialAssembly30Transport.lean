module

public import Strichartz.RadialAssembly30Decomposition
import all Strichartz.RadialAssembly30Decomposition

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Pulling the actual radial rectangle back through one common physical
symmetry. The two arcs and the shared Gaussian width are transported together. -/
noncomputable section
open MeasureTheory Real Set
namespace Strichartz.Free
namespace ProductSymmetry
open Gauss

def SharedWidthInverse (S : ProductSymmetry) :=
  ∀ {b : ℂ} {p : PlaneH} {q : LineH}, Width b p → Width b q →
    ∃ a : ℂ,Width a (S.plane.symm p) ∧ Width a (S.line.symm q)

/-- One time set works for both physical densities and for every coefficient
row. This is a transport identity, independent of the endpoint inequalities. -/
structure ArcTransport (S : ProductSymmetry) where
  timeSet : Set ℝ → Set ℝ
  measurable : ∀ {I : Set ℝ},MeasurableSet I → MeasurableSet (timeSet I)
  plane : ∀ {F : H} {ι : Type} (d : Decomposition F ι) (c : TwoArcs.Data)
    {I : Set ℝ},MeasurableSet I →
      (d.mapSymmetry S).arcPlane c I=d.arcPlane c (timeSet I)
  line : ∀ {F : H} {ι : Type} (d : Decomposition F ι) (c : TwoArcs.Data)
    {I : Set ℝ},MeasurableSet I →
      (d.mapSymmetry S).arcLine c I=d.arcLine c (timeSet I)

end ProductSymmetry
namespace Decomposition
open Gauss ArcBounds
variable {F : H} {ι : Type} (d : Decomposition F ι)

theorem radialRectangle_of_map (S : ProductSymmetry) (hW : S.SharedWidthInverse)
    (hT : S.ArcTransport) {g : PlaneH} {u : ℝ}
    (h : (d.mapSymmetry S).RadialRectangle (S.plane g) u) : d.RadialRectangle g u := by
  obtain ⟨c,I,P,Q,b,r,v,t₁,y,k,E₁,E₂,ha,hI,hrow,hq₀,hq,hr,hv,
    ht,ht',hy,hey,hk,h₁,h₂,hz,he⟩ := h
  obtain ⟨b',hr',hv'⟩ := hW hr hv
  have hL : (d.mapSymmetry S).lineHit v=d.lineHit (S.line.symm v) := by
    simpa only [S.line.apply_symm_apply] using d.mapSymmetry_lineHit S (S.line.symm v)
  have hP : (d.mapSymmetry S).planeHit r=d.planeHit (S.plane.symm r) := by
    simpa only [S.plane.apply_symm_apply] using d.mapSymmetry_planeHit S (S.plane.symm r)
  rw [hT.line d c hI,hL] at h₁
  rw [hT.plane d c hI,hP,d.mapSymmetry_planeHit] at h₂
  exact ⟨c,hT.timeSet I,P,Q,b',S.plane.symm r,S.line.symm v,t₁,y,k,E₁,E₂,
    ha,hT.measurable hI,hrow,hq₀,hq,hr',hv',ht,ht',hy,hey,hk,h₁,h₂,hz,he⟩

end Decomposition
end Strichartz.Free
