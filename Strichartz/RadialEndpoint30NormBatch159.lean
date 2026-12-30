module

public import Strichartz.RadialFast30Batch159
import all Strichartz.RadialFast30Batch159
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1590 : NormCertificate := Strichartz.RadialFast30.norm1590.slow
theorem norm1590_valid : norm1590.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1590.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1590 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1590_valid)
def norm1591 : NormCertificate := Strichartz.RadialFast30.norm1591.slow
theorem norm1591_valid : norm1591.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1591.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1591 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1591_valid)
def norm1592 : NormCertificate := Strichartz.RadialFast30.norm1592.slow
theorem norm1592_valid : norm1592.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1592.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1592 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1592_valid)
def norm1593 : NormCertificate := Strichartz.RadialFast30.norm1593.slow
theorem norm1593_valid : norm1593.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1593.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1593 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1593_valid)
def norm1594 : NormCertificate := Strichartz.RadialFast30.norm1594.slow
theorem norm1594_valid : norm1594.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1594.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1594 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1594_valid)
def norm1595 : NormCertificate := Strichartz.RadialFast30.norm1595.slow
theorem norm1595_valid : norm1595.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1595.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1595 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1595_valid)
def norm1596 : NormCertificate := Strichartz.RadialFast30.norm1596.slow
theorem norm1596_valid : norm1596.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1596.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1596 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1596_valid)
def norm1597 : NormCertificate := Strichartz.RadialFast30.norm1597.slow
theorem norm1597_valid : norm1597.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1597.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1597 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1597_valid)
def norm1598 : NormCertificate := Strichartz.RadialFast30.norm1598.slow
theorem norm1598_valid : norm1598.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1598.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1598 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1598_valid)
def norm1599 : NormCertificate := Strichartz.RadialFast30.norm1599.slow
theorem norm1599_valid : norm1599.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1599.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1599 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1599_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
