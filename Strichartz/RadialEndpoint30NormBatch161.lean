module

public import Strichartz.RadialFast30Batch161
import all Strichartz.RadialFast30Batch161
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1610 : NormCertificate := Strichartz.RadialFast30.norm1610.slow
theorem norm1610_valid : norm1610.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1610.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1610 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1610_valid)
def norm1611 : NormCertificate := Strichartz.RadialFast30.norm1611.slow
theorem norm1611_valid : norm1611.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1611.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1611 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1611_valid)
def norm1612 : NormCertificate := Strichartz.RadialFast30.norm1612.slow
theorem norm1612_valid : norm1612.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1612.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1612 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1612_valid)
def norm1613 : NormCertificate := Strichartz.RadialFast30.norm1613.slow
theorem norm1613_valid : norm1613.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1613.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1613 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1613_valid)
def norm1614 : NormCertificate := Strichartz.RadialFast30.norm1614.slow
theorem norm1614_valid : norm1614.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1614.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1614 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1614_valid)
def norm1615 : NormCertificate := Strichartz.RadialFast30.norm1615.slow
theorem norm1615_valid : norm1615.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1615.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1615 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1615_valid)
def norm1616 : NormCertificate := Strichartz.RadialFast30.norm1616.slow
theorem norm1616_valid : norm1616.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1616.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1616 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1616_valid)
def norm1617 : NormCertificate := Strichartz.RadialFast30.norm1617.slow
theorem norm1617_valid : norm1617.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1617.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1617 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1617_valid)
def norm1618 : NormCertificate := Strichartz.RadialFast30.norm1618.slow
theorem norm1618_valid : norm1618.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1618.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1618 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1618_valid)
def norm1619 : NormCertificate := Strichartz.RadialFast30.norm1619.slow
theorem norm1619_valid : norm1619.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1619.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1619 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1619_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
