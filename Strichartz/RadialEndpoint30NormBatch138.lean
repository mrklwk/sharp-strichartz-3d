module

public import Strichartz.RadialFast30Batch138
import all Strichartz.RadialFast30Batch138
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1380 : NormCertificate := Strichartz.RadialFast30.norm1380.slow
theorem norm1380_valid : norm1380.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1380.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1380 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1380_valid)
def norm1381 : NormCertificate := Strichartz.RadialFast30.norm1381.slow
theorem norm1381_valid : norm1381.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1381.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1381 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1381_valid)
def norm1382 : NormCertificate := Strichartz.RadialFast30.norm1382.slow
theorem norm1382_valid : norm1382.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1382.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1382 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1382_valid)
def norm1383 : NormCertificate := Strichartz.RadialFast30.norm1383.slow
theorem norm1383_valid : norm1383.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1383.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1383 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1383_valid)
def norm1384 : NormCertificate := Strichartz.RadialFast30.norm1384.slow
theorem norm1384_valid : norm1384.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1384.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1384 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1384_valid)
def norm1385 : NormCertificate := Strichartz.RadialFast30.norm1385.slow
theorem norm1385_valid : norm1385.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1385.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1385 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1385_valid)
def norm1386 : NormCertificate := Strichartz.RadialFast30.norm1386.slow
theorem norm1386_valid : norm1386.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1386.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1386 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1386_valid)
def norm1387 : NormCertificate := Strichartz.RadialFast30.norm1387.slow
theorem norm1387_valid : norm1387.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1387.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1387 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1387_valid)
def norm1388 : NormCertificate := Strichartz.RadialFast30.norm1388.slow
theorem norm1388_valid : norm1388.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1388.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1388 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1388_valid)
def norm1389 : NormCertificate := Strichartz.RadialFast30.norm1389.slow
theorem norm1389_valid : norm1389.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1389.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1389 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1389_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
