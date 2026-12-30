module

public import Strichartz.RadialFast30Batch151
import all Strichartz.RadialFast30Batch151
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1510 : NormCertificate := Strichartz.RadialFast30.norm1510.slow
theorem norm1510_valid : norm1510.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1510.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1510 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1510_valid)
def norm1511 : NormCertificate := Strichartz.RadialFast30.norm1511.slow
theorem norm1511_valid : norm1511.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1511.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1511 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1511_valid)
def norm1512 : NormCertificate := Strichartz.RadialFast30.norm1512.slow
theorem norm1512_valid : norm1512.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1512.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1512 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1512_valid)
def norm1513 : NormCertificate := Strichartz.RadialFast30.norm1513.slow
theorem norm1513_valid : norm1513.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1513.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1513 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1513_valid)
def norm1514 : NormCertificate := Strichartz.RadialFast30.norm1514.slow
theorem norm1514_valid : norm1514.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1514.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1514 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1514_valid)
def norm1515 : NormCertificate := Strichartz.RadialFast30.norm1515.slow
theorem norm1515_valid : norm1515.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1515.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1515 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1515_valid)
def norm1516 : NormCertificate := Strichartz.RadialFast30.norm1516.slow
theorem norm1516_valid : norm1516.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1516.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1516 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1516_valid)
def norm1517 : NormCertificate := Strichartz.RadialFast30.norm1517.slow
theorem norm1517_valid : norm1517.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1517.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1517 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1517_valid)
def norm1518 : NormCertificate := Strichartz.RadialFast30.norm1518.slow
theorem norm1518_valid : norm1518.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1518.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1518 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1518_valid)
def norm1519 : NormCertificate := Strichartz.RadialFast30.norm1519.slow
theorem norm1519_valid : norm1519.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1519.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1519 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1519_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
