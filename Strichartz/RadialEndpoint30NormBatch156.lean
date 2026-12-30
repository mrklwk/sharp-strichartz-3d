module

public import Strichartz.RadialFast30Batch156
import all Strichartz.RadialFast30Batch156
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1560 : NormCertificate := Strichartz.RadialFast30.norm1560.slow
theorem norm1560_valid : norm1560.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1560.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1560 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1560_valid)
def norm1561 : NormCertificate := Strichartz.RadialFast30.norm1561.slow
theorem norm1561_valid : norm1561.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1561.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1561 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1561_valid)
def norm1562 : NormCertificate := Strichartz.RadialFast30.norm1562.slow
theorem norm1562_valid : norm1562.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1562.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1562 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1562_valid)
def norm1563 : NormCertificate := Strichartz.RadialFast30.norm1563.slow
theorem norm1563_valid : norm1563.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1563.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1563 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1563_valid)
def norm1564 : NormCertificate := Strichartz.RadialFast30.norm1564.slow
theorem norm1564_valid : norm1564.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1564.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1564 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1564_valid)
def norm1565 : NormCertificate := Strichartz.RadialFast30.norm1565.slow
theorem norm1565_valid : norm1565.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1565.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1565 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1565_valid)
def norm1566 : NormCertificate := Strichartz.RadialFast30.norm1566.slow
theorem norm1566_valid : norm1566.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1566.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1566 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1566_valid)
def norm1567 : NormCertificate := Strichartz.RadialFast30.norm1567.slow
theorem norm1567_valid : norm1567.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1567.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1567 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1567_valid)
def norm1568 : NormCertificate := Strichartz.RadialFast30.norm1568.slow
theorem norm1568_valid : norm1568.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1568.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1568 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1568_valid)
def norm1569 : NormCertificate := Strichartz.RadialFast30.norm1569.slow
theorem norm1569_valid : norm1569.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1569.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1569 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1569_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
