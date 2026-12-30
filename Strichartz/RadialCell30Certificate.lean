module

public import Strichartz.RadialCell30Weights
import all Strichartz.RadialCell30Weights

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! One complete leaf certificate: every field to be checked is rational
arithmetic, a finite polynomial check, or an already proved arc enclosure. -/
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

structure CellCertificate where
  arc : ArcCertificate
  norm : NormCertificate
  time : TimeCertificate
  geometry : CellGeometry
  tangent : Tables.Tangent

namespace CellCertificate

structure Valid (c : CellCertificate) : Prop where
  arc : c.arc.Valid
  norm : c.norm.Valid c.arc
  time : c.time.check=true
  range : c.geometry.Range c.norm c.arc
  weights : c.geometry.Matches c.norm c.time
  tangent : c.tangent.good
  tangent_a : c.time.row.a=(c.tangent.u:ℚ)/1000000
  tangent_β : c.time.row.β=(c.tangent.v:ℚ)/1000000

theorem support (c : CellCertificate) (hc : c.Valid) :
    SupportingLine c.time.row.real.a c.time.row.real.β
      ((1-c.time.row.real.a)^2+c.time.row.real.β)
      ((4-14*c.time.row.real.a+10*(c.time.row.real.a^2+c.time.row.real.β))/3) := by
  have ha : c.time.row.real.a=c.tangent.a := by
    change (c.time.row.a:ℝ)=c.tangent.a
    rw [hc.tangent_a]
    simp only [Tables.Tangent.a,Tables.scale,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    norm_num
  have hb : c.time.row.real.β=c.tangent.β := by
    change (c.time.row.β:ℝ)=c.tangent.β
    rw [hc.tangent_β]
    simp only [Tables.Tangent.β,Tables.scale,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    norm_num
  rw [ha,hb]
  exact c.tangent.valid hc.tangent

end CellCertificate
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
