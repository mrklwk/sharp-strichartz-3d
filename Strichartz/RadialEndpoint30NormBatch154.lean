module

public import Strichartz.RadialFast30Batch154
import all Strichartz.RadialFast30Batch154
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1540 : NormCertificate := Strichartz.RadialFast30.norm1540.slow
theorem norm1540_valid : norm1540.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1540.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1540 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1540_valid)
def norm1541 : NormCertificate := Strichartz.RadialFast30.norm1541.slow
theorem norm1541_valid : norm1541.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1541.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1541 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1541_valid)
def norm1542 : NormCertificate := Strichartz.RadialFast30.norm1542.slow
theorem norm1542_valid : norm1542.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1542.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1542 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1542_valid)
def norm1543 : NormCertificate := Strichartz.RadialFast30.norm1543.slow
theorem norm1543_valid : norm1543.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1543.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1543 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1543_valid)
def norm1544 : NormCertificate := Strichartz.RadialFast30.norm1544.slow
theorem norm1544_valid : norm1544.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1544.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1544 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1544_valid)
def norm1545 : NormCertificate := Strichartz.RadialFast30.norm1545.slow
theorem norm1545_valid : norm1545.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1545.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1545 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1545_valid)
def norm1546 : NormCertificate := Strichartz.RadialFast30.norm1546.slow
theorem norm1546_valid : norm1546.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1546.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1546 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1546_valid)
def norm1547 : NormCertificate := Strichartz.RadialFast30.norm1547.slow
theorem norm1547_valid : norm1547.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1547.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1547 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1547_valid)
def norm1548 : NormCertificate := Strichartz.RadialFast30.norm1548.slow
theorem norm1548_valid : norm1548.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1548.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1548 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1548_valid)
def norm1549 : NormCertificate := Strichartz.RadialFast30.norm1549.slow
theorem norm1549_valid : norm1549.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1549.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1549 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1549_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
