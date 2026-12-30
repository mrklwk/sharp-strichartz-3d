module

public import Strichartz.RadialFast30Batch134
import all Strichartz.RadialFast30Batch134
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1340 : NormCertificate := Strichartz.RadialFast30.norm1340.slow
theorem norm1340_valid : norm1340.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1340.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1340 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1340_valid)
def norm1341 : NormCertificate := Strichartz.RadialFast30.norm1341.slow
theorem norm1341_valid : norm1341.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1341.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1341 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1341_valid)
def norm1342 : NormCertificate := Strichartz.RadialFast30.norm1342.slow
theorem norm1342_valid : norm1342.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1342.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1342 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1342_valid)
def norm1343 : NormCertificate := Strichartz.RadialFast30.norm1343.slow
theorem norm1343_valid : norm1343.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1343.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1343 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1343_valid)
def norm1344 : NormCertificate := Strichartz.RadialFast30.norm1344.slow
theorem norm1344_valid : norm1344.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1344.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1344 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1344_valid)
def norm1345 : NormCertificate := Strichartz.RadialFast30.norm1345.slow
theorem norm1345_valid : norm1345.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1345.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1345 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1345_valid)
def norm1346 : NormCertificate := Strichartz.RadialFast30.norm1346.slow
theorem norm1346_valid : norm1346.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1346.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1346 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1346_valid)
def norm1347 : NormCertificate := Strichartz.RadialFast30.norm1347.slow
theorem norm1347_valid : norm1347.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1347.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1347 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1347_valid)
def norm1348 : NormCertificate := Strichartz.RadialFast30.norm1348.slow
theorem norm1348_valid : norm1348.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1348.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1348 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1348_valid)
def norm1349 : NormCertificate := Strichartz.RadialFast30.norm1349.slow
theorem norm1349_valid : norm1349.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1349.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1349 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1349_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
