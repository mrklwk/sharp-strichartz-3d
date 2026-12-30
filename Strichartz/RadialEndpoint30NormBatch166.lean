module

public import Strichartz.RadialFast30Batch166
import all Strichartz.RadialFast30Batch166
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1660 : NormCertificate := Strichartz.RadialFast30.norm1660.slow
theorem norm1660_valid : norm1660.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1660.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1660 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1660_valid)
def norm1661 : NormCertificate := Strichartz.RadialFast30.norm1661.slow
theorem norm1661_valid : norm1661.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1661.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1661 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1661_valid)
def norm1662 : NormCertificate := Strichartz.RadialFast30.norm1662.slow
theorem norm1662_valid : norm1662.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1662.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1662 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1662_valid)
def norm1663 : NormCertificate := Strichartz.RadialFast30.norm1663.slow
theorem norm1663_valid : norm1663.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1663.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1663 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1663_valid)
def norm1664 : NormCertificate := Strichartz.RadialFast30.norm1664.slow
theorem norm1664_valid : norm1664.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1664.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1664 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1664_valid)
def norm1665 : NormCertificate := Strichartz.RadialFast30.norm1665.slow
theorem norm1665_valid : norm1665.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1665.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1665 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1665_valid)
def norm1666 : NormCertificate := Strichartz.RadialFast30.norm1666.slow
theorem norm1666_valid : norm1666.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1666.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1666 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1666_valid)
def norm1667 : NormCertificate := Strichartz.RadialFast30.norm1667.slow
theorem norm1667_valid : norm1667.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1667.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1667 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1667_valid)
def norm1668 : NormCertificate := Strichartz.RadialFast30.norm1668.slow
theorem norm1668_valid : norm1668.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1668.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1668 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1668_valid)
def norm1669 : NormCertificate := Strichartz.RadialFast30.norm1669.slow
theorem norm1669_valid : norm1669.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1669.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1669 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1669_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
