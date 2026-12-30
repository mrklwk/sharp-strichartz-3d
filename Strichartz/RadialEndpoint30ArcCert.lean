module

public import Strichartz.RadialEndpoint30Angles
import all Strichartz.RadialEndpoint30Angles

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The data checked here are rational enclosures, rather than floating
point samples. The check implies the true arc mass and every retained
Fourier coefficient lie in the exported intervals. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure ArcCertificate where
  x : ℚ
  massBound : Interval
  coeff : List Interval
  deriving Repr

namespace ArcCertificate
def read (a : ArcCertificate) (n : ℕ) : Interval := a.coeff.getD n (Interval.point 0)
def Valid (a : ArcCertificate) : Prop :=
  0≤a.x ∧ a.x≤1 ∧
  a.massBound.lo≤(mass a.x).lo ∧ (mass a.x).hi≤a.massBound.hi ∧
  ∀n : Fin 17, (a.read n).lo≤(coefficient a.x (n+2)).lo ∧
    (coefficient a.x (n+2)).hi≤(a.read n).hi

instance (a : ArcCertificate) : Decidable a.Valid := by unfold Valid; infer_instance

theorem mass_mem (a : ArcCertificate) (ha : a.Valid) :
    a.massBound.Contains (RadialScalar30.angle (a.x:ℝ)/Real.pi) :=
  (RadialEndpoint30.mass_mem ha.1 ha.2.1).weaken ha.2.2.1 ha.2.2.2.1

theorem coefficient_mem (a : ArcCertificate) (ha : a.Valid) (n : Fin 17) :
    (a.read n).Contains ((ArcBounds.arcCoefficient (RadialScalar30.angle (a.x:ℝ)) (n+2)).re) :=
  (RadialEndpoint30.coefficient_mem a.x (by omega)).weaken
    (ha.2.2.2.2 n).1 (ha.2.2.2.2 n).2

end ArcCertificate
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
