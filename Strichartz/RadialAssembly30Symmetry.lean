module

public import Strichartz.RadialAssembly30Transport
import all Strichartz.RadialAssembly30Transport
public import Strichartz.RadialCovariance30NormalizeWidth
import all Strichartz.RadialCovariance30NormalizeWidth

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The common-width and arc-transport contracts are stable under physical
composition. Every Gaussian normalization word has the common-width property. -/
noncomputable section
open MeasureTheory Real
namespace Strichartz.Free
namespace ProductSymmetry
open Gauss RadialCovariance

theorem sharedWidthInverse_refl : SharedWidthInverse refl :=
  fun hp hq => ⟨_,hp,hq⟩

theorem SharedWidthInverse.trans {S T : ProductSymmetry}
    (hS : S.SharedWidthInverse) (hT : T.SharedWidthInverse) : (S.trans T).SharedWidthInverse := by
  intro b p q hp hq
  obtain ⟨c,hp',hq'⟩ := hT hp hq
  obtain ⟨a,hp'',hq''⟩ := hS hp' hq'
  exact ⟨a,hp'',hq''⟩

theorem sharedWidthInverse_chirp (κ : ℝ) : (ProductSymmetry.chirp κ).SharedWidthInverse :=
  fun hp hq => ⟨_,width_chirp_symm hp κ,width_chirp_symm hq κ⟩

theorem sharedWidthInverse_weyl (y p : R3) : (ProductSymmetry.weyl y p).SharedWidthInverse :=
  fun hp hq => ⟨_,width_weyl_symm hp y.ofLp.1 p.ofLp.1,width_weyl_symm hq y.ofLp.2 p.ofLp.2⟩

theorem sharedWidthInverse_timeShift (τ : ℝ) : (timeShift τ).SharedWidthInverse :=
  fun hp hq => ⟨_,width_plane_flow hp (-τ),width_line_flow hq (-τ)⟩

def inverse : ProductSymmetry :=
  (ProductSymmetry.chirp (-1)).trans ((timeShift (1/2)).trans (ProductSymmetry.chirp (-1)))

def orient (flip : Bool) : ProductSymmetry := if flip then inverse else refl

def normalize (κ τ : ℝ) (flip : Bool) : ProductSymmetry :=
  (ProductSymmetry.chirp κ).trans ((timeShift τ).trans (orient flip))

theorem sharedWidthInverse_inverse : inverse.SharedWidthInverse :=
  SharedWidthInverse.trans (sharedWidthInverse_chirp (-1)) (SharedWidthInverse.trans (sharedWidthInverse_timeShift (1/2)) (sharedWidthInverse_chirp (-1)))

theorem sharedWidthInverse_orient (flip : Bool) : (orient flip).SharedWidthInverse := by
  cases flip
  · exact sharedWidthInverse_refl
  · exact sharedWidthInverse_inverse

theorem sharedWidthInverse_normalize (κ τ : ℝ) (flip : Bool) : (normalize κ τ flip).SharedWidthInverse :=
  SharedWidthInverse.trans (sharedWidthInverse_chirp κ) (SharedWidthInverse.trans (sharedWidthInverse_timeShift τ) (sharedWidthInverse_orient flip))

def ArcTransport.refl : ArcTransport ProductSymmetry.refl where
  timeSet := id
  measurable h := h
  plane := by intro F ι d c I h; rfl
  line := by intro F ι d c I h; rfl

def ArcTransport.trans {S T : ProductSymmetry} (hS : S.ArcTransport) (hT : T.ArcTransport) :
    (S.trans T).ArcTransport where
  timeSet I := hS.timeSet (hT.timeSet I)
  measurable h := hS.measurable (hT.measurable h)
  plane := by
    intro F ι d c I h
    change ((d.mapSymmetry S).mapSymmetry T).arcPlane c _=_
    rw [hT.plane _ _ h,hS.plane _ _ (hT.measurable h)]
  line := by
    intro F ι d c I h
    change ((d.mapSymmetry S).mapSymmetry T).arcLine c _=_
    rw [hT.line _ _ h,hS.line _ _ (hT.measurable h)]

def ArcTransport.inverse (hc : ∀κ,(ProductSymmetry.chirp κ).ArcTransport)
    (ht : ∀τ,(timeShift τ).ArcTransport) : ProductSymmetry.inverse.ArcTransport :=
  (hc (-1)).trans ((ht (1/2)).trans (hc (-1)))

def ArcTransport.orient (hc : ∀κ,(ProductSymmetry.chirp κ).ArcTransport)
    (ht : ∀τ,(timeShift τ).ArcTransport) (flip : Bool) : (ProductSymmetry.orient flip).ArcTransport := by
  cases flip
  · exact .refl
  · exact .inverse hc ht

def ArcTransport.normalize (hc : ∀κ,(ProductSymmetry.chirp κ).ArcTransport)
    (ht : ∀τ,(timeShift τ).ArcTransport) (κ τ : ℝ) (flip : Bool) :
    (ProductSymmetry.normalize κ τ flip).ArcTransport :=
  (hc κ).trans ((ht τ).trans (.orient hc ht flip))

end ProductSymmetry
end Strichartz.Free
