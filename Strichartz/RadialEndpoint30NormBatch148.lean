module

public import Strichartz.RadialFast30Batch148
import all Strichartz.RadialFast30Batch148
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1480 : NormCertificate := Strichartz.RadialFast30.norm1480.slow
theorem norm1480_valid : norm1480.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1480.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1480 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1480_valid)
def norm1481 : NormCertificate := Strichartz.RadialFast30.norm1481.slow
theorem norm1481_valid : norm1481.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1481.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1481 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1481_valid)
def norm1482 : NormCertificate := Strichartz.RadialFast30.norm1482.slow
theorem norm1482_valid : norm1482.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1482.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1482 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1482_valid)
def norm1483 : NormCertificate := Strichartz.RadialFast30.norm1483.slow
theorem norm1483_valid : norm1483.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1483.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1483 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1483_valid)
def norm1484 : NormCertificate := Strichartz.RadialFast30.norm1484.slow
theorem norm1484_valid : norm1484.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1484.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1484 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1484_valid)
def norm1485 : NormCertificate := Strichartz.RadialFast30.norm1485.slow
theorem norm1485_valid : norm1485.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1485.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1485 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1485_valid)
def norm1486 : NormCertificate := Strichartz.RadialFast30.norm1486.slow
theorem norm1486_valid : norm1486.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1486.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1486 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1486_valid)
def norm1487 : NormCertificate := Strichartz.RadialFast30.norm1487.slow
theorem norm1487_valid : norm1487.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1487.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1487 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1487_valid)
def norm1488 : NormCertificate := Strichartz.RadialFast30.norm1488.slow
theorem norm1488_valid : norm1488.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1488.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1488 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1488_valid)
def norm1489 : NormCertificate := Strichartz.RadialFast30.norm1489.slow
theorem norm1489_valid : norm1489.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1489.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1489 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1489_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
