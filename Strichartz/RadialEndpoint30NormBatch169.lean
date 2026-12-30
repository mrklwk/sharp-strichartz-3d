module

public import Strichartz.RadialFast30Batch169
import all Strichartz.RadialFast30Batch169
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1690 : NormCertificate := Strichartz.RadialFast30.norm1690.slow
theorem norm1690_valid : norm1690.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1690.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1690 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1690_valid)
def norm1691 : NormCertificate := Strichartz.RadialFast30.norm1691.slow
theorem norm1691_valid : norm1691.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1691.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1691 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1691_valid)
def norm1692 : NormCertificate := Strichartz.RadialFast30.norm1692.slow
theorem norm1692_valid : norm1692.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1692.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1692 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1692_valid)
def norm1693 : NormCertificate := Strichartz.RadialFast30.norm1693.slow
theorem norm1693_valid : norm1693.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1693.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1693 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1693_valid)
def norm1694 : NormCertificate := Strichartz.RadialFast30.norm1694.slow
theorem norm1694_valid : norm1694.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1694.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1694 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1694_valid)
def norm1695 : NormCertificate := Strichartz.RadialFast30.norm1695.slow
theorem norm1695_valid : norm1695.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1695.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1695 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1695_valid)
def norm1696 : NormCertificate := Strichartz.RadialFast30.norm1696.slow
theorem norm1696_valid : norm1696.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1696.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1696 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1696_valid)
def norm1697 : NormCertificate := Strichartz.RadialFast30.norm1697.slow
theorem norm1697_valid : norm1697.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1697.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1697 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1697_valid)
def norm1698 : NormCertificate := Strichartz.RadialFast30.norm1698.slow
theorem norm1698_valid : norm1698.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1698.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1698 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1698_valid)
def norm1699 : NormCertificate := Strichartz.RadialFast30.norm1699.slow
theorem norm1699_valid : norm1699.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1699.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1699 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1699_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
