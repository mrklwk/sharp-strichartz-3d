module

public import Strichartz.RadialFast30Batch160
import all Strichartz.RadialFast30Batch160
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1600 : NormCertificate := Strichartz.RadialFast30.norm1600.slow
theorem norm1600_valid : norm1600.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1600.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1600 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1600_valid)
def norm1601 : NormCertificate := Strichartz.RadialFast30.norm1601.slow
theorem norm1601_valid : norm1601.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1601.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1601 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1601_valid)
def norm1602 : NormCertificate := Strichartz.RadialFast30.norm1602.slow
theorem norm1602_valid : norm1602.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1602.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1602 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1602_valid)
def norm1603 : NormCertificate := Strichartz.RadialFast30.norm1603.slow
theorem norm1603_valid : norm1603.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1603.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1603 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1603_valid)
def norm1604 : NormCertificate := Strichartz.RadialFast30.norm1604.slow
theorem norm1604_valid : norm1604.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1604.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1604 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1604_valid)
def norm1605 : NormCertificate := Strichartz.RadialFast30.norm1605.slow
theorem norm1605_valid : norm1605.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1605.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1605 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1605_valid)
def norm1606 : NormCertificate := Strichartz.RadialFast30.norm1606.slow
theorem norm1606_valid : norm1606.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1606.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1606 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1606_valid)
def norm1607 : NormCertificate := Strichartz.RadialFast30.norm1607.slow
theorem norm1607_valid : norm1607.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1607.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1607 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1607_valid)
def norm1608 : NormCertificate := Strichartz.RadialFast30.norm1608.slow
theorem norm1608_valid : norm1608.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1608.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1608 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1608_valid)
def norm1609 : NormCertificate := Strichartz.RadialFast30.norm1609.slow
theorem norm1609_valid : norm1609.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1609.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1609 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1609_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
