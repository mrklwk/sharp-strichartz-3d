module

public import Strichartz.RadialFast30Batch163
import all Strichartz.RadialFast30Batch163
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1630 : NormCertificate := Strichartz.RadialFast30.norm1630.slow
theorem norm1630_valid : norm1630.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1630.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1630 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1630_valid)
def norm1631 : NormCertificate := Strichartz.RadialFast30.norm1631.slow
theorem norm1631_valid : norm1631.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1631.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1631 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1631_valid)
def norm1632 : NormCertificate := Strichartz.RadialFast30.norm1632.slow
theorem norm1632_valid : norm1632.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1632.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1632 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1632_valid)
def norm1633 : NormCertificate := Strichartz.RadialFast30.norm1633.slow
theorem norm1633_valid : norm1633.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1633.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1633 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1633_valid)
def norm1634 : NormCertificate := Strichartz.RadialFast30.norm1634.slow
theorem norm1634_valid : norm1634.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1634.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1634 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1634_valid)
def norm1635 : NormCertificate := Strichartz.RadialFast30.norm1635.slow
theorem norm1635_valid : norm1635.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1635.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1635 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1635_valid)
def norm1636 : NormCertificate := Strichartz.RadialFast30.norm1636.slow
theorem norm1636_valid : norm1636.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1636.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1636 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1636_valid)
def norm1637 : NormCertificate := Strichartz.RadialFast30.norm1637.slow
theorem norm1637_valid : norm1637.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1637.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1637 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1637_valid)
def norm1638 : NormCertificate := Strichartz.RadialFast30.norm1638.slow
theorem norm1638_valid : norm1638.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1638.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1638 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1638_valid)
def norm1639 : NormCertificate := Strichartz.RadialFast30.norm1639.slow
theorem norm1639_valid : norm1639.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1639.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1639 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1639_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
