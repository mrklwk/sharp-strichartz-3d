module

public import Strichartz.RadialFast30Batch165
import all Strichartz.RadialFast30Batch165
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1650 : NormCertificate := Strichartz.RadialFast30.norm1650.slow
theorem norm1650_valid : norm1650.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1650.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1650 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1650_valid)
def norm1651 : NormCertificate := Strichartz.RadialFast30.norm1651.slow
theorem norm1651_valid : norm1651.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1651.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1651 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1651_valid)
def norm1652 : NormCertificate := Strichartz.RadialFast30.norm1652.slow
theorem norm1652_valid : norm1652.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1652.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1652 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1652_valid)
def norm1653 : NormCertificate := Strichartz.RadialFast30.norm1653.slow
theorem norm1653_valid : norm1653.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1653.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1653 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1653_valid)
def norm1654 : NormCertificate := Strichartz.RadialFast30.norm1654.slow
theorem norm1654_valid : norm1654.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1654.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1654 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1654_valid)
def norm1655 : NormCertificate := Strichartz.RadialFast30.norm1655.slow
theorem norm1655_valid : norm1655.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1655.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1655 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1655_valid)
def norm1656 : NormCertificate := Strichartz.RadialFast30.norm1656.slow
theorem norm1656_valid : norm1656.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1656.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1656 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1656_valid)
def norm1657 : NormCertificate := Strichartz.RadialFast30.norm1657.slow
theorem norm1657_valid : norm1657.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1657.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1657 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1657_valid)
def norm1658 : NormCertificate := Strichartz.RadialFast30.norm1658.slow
theorem norm1658_valid : norm1658.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1658.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1658 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1658_valid)
def norm1659 : NormCertificate := Strichartz.RadialFast30.norm1659.slow
theorem norm1659_valid : norm1659.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1659.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1659 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1659_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
