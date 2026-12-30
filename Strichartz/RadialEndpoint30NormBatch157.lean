module

public import Strichartz.RadialFast30Batch157
import all Strichartz.RadialFast30Batch157
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1570 : NormCertificate := Strichartz.RadialFast30.norm1570.slow
theorem norm1570_valid : norm1570.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1570.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1570 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1570_valid)
def norm1571 : NormCertificate := Strichartz.RadialFast30.norm1571.slow
theorem norm1571_valid : norm1571.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1571.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1571 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1571_valid)
def norm1572 : NormCertificate := Strichartz.RadialFast30.norm1572.slow
theorem norm1572_valid : norm1572.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1572.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1572 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1572_valid)
def norm1573 : NormCertificate := Strichartz.RadialFast30.norm1573.slow
theorem norm1573_valid : norm1573.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1573.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1573 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1573_valid)
def norm1574 : NormCertificate := Strichartz.RadialFast30.norm1574.slow
theorem norm1574_valid : norm1574.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1574.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1574 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1574_valid)
def norm1575 : NormCertificate := Strichartz.RadialFast30.norm1575.slow
theorem norm1575_valid : norm1575.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1575.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1575 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1575_valid)
def norm1576 : NormCertificate := Strichartz.RadialFast30.norm1576.slow
theorem norm1576_valid : norm1576.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1576.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1576 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1576_valid)
def norm1577 : NormCertificate := Strichartz.RadialFast30.norm1577.slow
theorem norm1577_valid : norm1577.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1577.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1577 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1577_valid)
def norm1578 : NormCertificate := Strichartz.RadialFast30.norm1578.slow
theorem norm1578_valid : norm1578.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1578.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1578 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1578_valid)
def norm1579 : NormCertificate := Strichartz.RadialFast30.norm1579.slow
theorem norm1579_valid : norm1579.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1579.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1579 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1579_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
