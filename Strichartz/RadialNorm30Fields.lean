module

public import Strichartz.RadialEndpoint30NormCert
import all Strichartz.RadialEndpoint30NormCert

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The amplitude and error fields of each checked norm certificate
bound the actual radial quantities on its full width interval. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30.NormCertificate

theorem plane_C_lower (c : NormCertificate) (a : ArcCertificate)
    (ha : a.Valid) (hc : c.Valid a) {z : ℝ} (hz : c.planeBox.z.Contains z) :
    (c.planeC:ℝ)≤4*(c.planeA:ℝ)*RadialScalar30.angle a.x/Real.pi+
      (c.k:ℝ)*Real.sqrt (1-z^2) := by
  rcases hc with ⟨_,_,_,_,_,hbox,_,_,_,_,_,hC,rest⟩
  have hh := amplitudeI_mem a ha (4*c.planeA) c.k (c.planeBox.root_mem hbox hz)
  have hC' : (c.planeC:ℝ)≤((amplitudeI a (4*c.planeA) c.k c.planeBox.root).lo:ℝ) :=
    by exact_mod_cast hC
  simpa only [Rat.cast_mul,Rat.cast_ofNat] using hC'.trans hh.1

theorem line_C_lower (c : NormCertificate) (a : ArcCertificate)
    (ha : a.Valid) (hc : c.Valid a) {z : ℝ} (hz : c.lineBox.z.Contains z) :
    (c.lineC:ℝ)≤(c.lineA:ℝ)*(6*(c.lineC₃:ℝ)+10*(c.lineC₄:ℝ))*
      RadialScalar30.angle a.x/Real.pi+(c.k:ℝ)*Real.sqrt (Real.sqrt (1-z^2)) := by
  rcases hc with ⟨_,_,_,_,_,_,hbox,_,_,_,_,_,hC,rest⟩
  have hh := amplitudeI_mem a ha (c.lineA*(6*c.lineC₃+10*c.lineC₄)) c.k
    (c.lineBox.fourth_mem hbox hz)
  have hC' : (c.lineC:ℝ)≤((amplitudeI a (c.lineA*(6*c.lineC₃+10*c.lineC₄)) c.k c.lineBox.fourth).lo:ℝ) :=
    by exact_mod_cast hC
  simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_ofNat] using hC'.trans hh.1

theorem plane_E_lower (c : NormCertificate) (a : ArcCertificate)
    (ha : a.Valid) (hc : c.Valid a) :
    (c.planeE:ℝ)≤(c.planeEWeight:ℝ)*RadialScalar30.angle a.x/Real.pi := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE,_⟩
  have he : (c.planeE:ℝ)≤((massI a c.planeEWeight).lo:ℝ) := by exact_mod_cast hE
  exact he.trans (massI_mem a ha c.planeEWeight).1

theorem line_E_lower (c : NormCertificate) (a : ArcCertificate)
    (ha : a.Valid) (hc : c.Valid a) :
    (c.lineE:ℝ)≤(c.lineEWeight:ℝ)*RadialScalar30.angle a.x/Real.pi := by
  rcases hc with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hE⟩
  have he : (c.lineE:ℝ)≤((massI a c.lineEWeight).lo:ℝ) := by exact_mod_cast hE
  exact he.trans (massI_mem a ha c.lineEWeight).1

end Strichartz.Free.Stability.SixProbe.RadialEndpoint30.NormCertificate
