module

public import Strichartz.RadialEndpoint30NormBounds
import all Strichartz.RadialEndpoint30NormBounds

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure NormCertificate where
  planeA : ℚ
  lineA : ℚ
  lineC₃ : ℚ
  lineC₄ : ℚ
  k : ℚ
  planeBox : RootBox
  lineBox : RootBox
  planeC : ℚ
  lineC : ℚ
  planeN : ℚ
  lineN : ℚ
  planeEWeight : ℚ
  lineEWeight : ℚ
  planeE : ℚ
  lineE : ℚ
  deriving Repr

namespace NormCertificate
def Valid (c : NormCertificate) (a : ArcCertificate) : Prop :=
  0≤c.planeA ∧ 0≤c.lineA ∧ 0≤c.lineC₃ ∧ 0≤c.lineC₄ ∧ 0≤c.k ∧
  c.planeBox.Valid ∧ c.lineBox.Valid ∧
  0≤c.planeC ∧ 0≤c.lineC ∧ 0≤c.planeN ∧ 0≤c.lineN ∧
  c.planeC≤(amplitudeI a (4*c.planeA) c.k c.planeBox.root).lo ∧
  c.lineC≤(amplitudeI a (c.lineA*(6*c.lineC₃+10*c.lineC₄)) c.k c.lineBox.fourth).lo ∧
  (planeBound a c.planeA c.k c.planeBox).hi≤c.planeN^2 ∧
  (lineBound a c.lineA c.lineC₃ c.lineC₄ c.k c.lineBox).hi≤c.lineN^2 ∧
  c.planeE≤(massI a c.planeEWeight).lo ∧ c.lineE≤(massI a c.lineEWeight).lo

instance (c : NormCertificate) (a : ArcCertificate) : Decidable (c.Valid a) := by
  unfold Valid; infer_instance

theorem plane_upper (c : NormCertificate) (a : ArcCertificate) (ha : a.Valid) (hc : c.Valid a)
    {z : ℝ} (hz : c.planeBox.z.Contains z) :
    RadialScalar30.planeUpper (c.planeA:ℝ) (RadialScalar30.angle a.x) c.k (-z)≤(c.planeN:ℝ)^2 := by
  rcases hc with ⟨hA,_,_,_,hk,hbox,_,_,_,_,_,_,_,hN,rest⟩
  exact (planeBound_upper a ha c.planeA c.k c.planeBox hbox hA hk hz).trans
    (by exact_mod_cast hN)

theorem line_upper (c : NormCertificate) (a : ArcCertificate) (ha : a.Valid) (hc : c.Valid a)
    {z : ℝ} (hz : c.lineBox.z.Contains z) :
    RadialScalar30.lineUpper (c.lineA:ℝ) c.lineC₃ c.lineC₄ (Real.pi-RadialScalar30.angle a.x) c.k z≤
      (c.lineN:ℝ)^2 := by
  rcases hc with ⟨_,hA,h3,h4,hk,_,hbox,_,_,_,_,_,_,_,hN,rest⟩
  exact (lineBound_upper a ha c.lineA c.lineC₃ c.lineC₄ c.k c.lineBox hbox hA h3 h4 hk hz).trans
    (by exact_mod_cast hN)

end NormCertificate
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
