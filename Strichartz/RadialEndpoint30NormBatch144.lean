module

public import Strichartz.RadialFast30Batch144
import all Strichartz.RadialFast30Batch144
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1440 : NormCertificate := Strichartz.RadialFast30.norm1440.slow
theorem norm1440_valid : norm1440.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1440.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1440 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1440_valid)
def norm1441 : NormCertificate := Strichartz.RadialFast30.norm1441.slow
theorem norm1441_valid : norm1441.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1441.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1441 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1441_valid)
def norm1442 : NormCertificate := Strichartz.RadialFast30.norm1442.slow
theorem norm1442_valid : norm1442.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1442.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1442 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1442_valid)
def norm1443 : NormCertificate := Strichartz.RadialFast30.norm1443.slow
theorem norm1443_valid : norm1443.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1443.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1443 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1443_valid)
def norm1444 : NormCertificate := Strichartz.RadialFast30.norm1444.slow
theorem norm1444_valid : norm1444.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1444.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1444 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1444_valid)
def norm1445 : NormCertificate := Strichartz.RadialFast30.norm1445.slow
theorem norm1445_valid : norm1445.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1445.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1445 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1445_valid)
def norm1446 : NormCertificate := Strichartz.RadialFast30.norm1446.slow
theorem norm1446_valid : norm1446.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1446.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1446 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1446_valid)
def norm1447 : NormCertificate := Strichartz.RadialFast30.norm1447.slow
theorem norm1447_valid : norm1447.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1447.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1447 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1447_valid)
def norm1448 : NormCertificate := Strichartz.RadialFast30.norm1448.slow
theorem norm1448_valid : norm1448.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1448.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1448 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1448_valid)
def norm1449 : NormCertificate := Strichartz.RadialFast30.norm1449.slow
theorem norm1449_valid : norm1449.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1449.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1449 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1449_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
