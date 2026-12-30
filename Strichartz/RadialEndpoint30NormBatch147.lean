module

public import Strichartz.RadialFast30Batch147
import all Strichartz.RadialFast30Batch147
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1470 : NormCertificate := Strichartz.RadialFast30.norm1470.slow
theorem norm1470_valid : norm1470.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1470.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1470 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1470_valid)
def norm1471 : NormCertificate := Strichartz.RadialFast30.norm1471.slow
theorem norm1471_valid : norm1471.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1471.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1471 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1471_valid)
def norm1472 : NormCertificate := Strichartz.RadialFast30.norm1472.slow
theorem norm1472_valid : norm1472.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1472.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1472 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1472_valid)
def norm1473 : NormCertificate := Strichartz.RadialFast30.norm1473.slow
theorem norm1473_valid : norm1473.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1473.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1473 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1473_valid)
def norm1474 : NormCertificate := Strichartz.RadialFast30.norm1474.slow
theorem norm1474_valid : norm1474.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1474.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1474 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1474_valid)
def norm1475 : NormCertificate := Strichartz.RadialFast30.norm1475.slow
theorem norm1475_valid : norm1475.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1475.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1475 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1475_valid)
def norm1476 : NormCertificate := Strichartz.RadialFast30.norm1476.slow
theorem norm1476_valid : norm1476.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1476.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1476 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1476_valid)
def norm1477 : NormCertificate := Strichartz.RadialFast30.norm1477.slow
theorem norm1477_valid : norm1477.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1477.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1477 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1477_valid)
def norm1478 : NormCertificate := Strichartz.RadialFast30.norm1478.slow
theorem norm1478_valid : norm1478.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1478.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1478 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1478_valid)
def norm1479 : NormCertificate := Strichartz.RadialFast30.norm1479.slow
theorem norm1479_valid : norm1479.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1479.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1479 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1479_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
