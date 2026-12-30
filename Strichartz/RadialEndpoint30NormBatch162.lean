module

public import Strichartz.RadialFast30Batch162
import all Strichartz.RadialFast30Batch162
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1620 : NormCertificate := Strichartz.RadialFast30.norm1620.slow
theorem norm1620_valid : norm1620.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1620.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1620 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1620_valid)
def norm1621 : NormCertificate := Strichartz.RadialFast30.norm1621.slow
theorem norm1621_valid : norm1621.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1621.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1621 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1621_valid)
def norm1622 : NormCertificate := Strichartz.RadialFast30.norm1622.slow
theorem norm1622_valid : norm1622.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1622.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1622 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1622_valid)
def norm1623 : NormCertificate := Strichartz.RadialFast30.norm1623.slow
theorem norm1623_valid : norm1623.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1623.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1623 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1623_valid)
def norm1624 : NormCertificate := Strichartz.RadialFast30.norm1624.slow
theorem norm1624_valid : norm1624.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1624.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1624 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1624_valid)
def norm1625 : NormCertificate := Strichartz.RadialFast30.norm1625.slow
theorem norm1625_valid : norm1625.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1625.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1625 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1625_valid)
def norm1626 : NormCertificate := Strichartz.RadialFast30.norm1626.slow
theorem norm1626_valid : norm1626.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1626.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1626 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1626_valid)
def norm1627 : NormCertificate := Strichartz.RadialFast30.norm1627.slow
theorem norm1627_valid : norm1627.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1627.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1627 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1627_valid)
def norm1628 : NormCertificate := Strichartz.RadialFast30.norm1628.slow
theorem norm1628_valid : norm1628.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1628.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1628 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1628_valid)
def norm1629 : NormCertificate := Strichartz.RadialFast30.norm1629.slow
theorem norm1629_valid : norm1629.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1629.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1629 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1629_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
