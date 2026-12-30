module

public import Strichartz.RadialFast30Batch141
import all Strichartz.RadialFast30Batch141
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1410 : NormCertificate := Strichartz.RadialFast30.norm1410.slow
theorem norm1410_valid : norm1410.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1410.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1410 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1410_valid)
def norm1411 : NormCertificate := Strichartz.RadialFast30.norm1411.slow
theorem norm1411_valid : norm1411.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1411.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1411 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1411_valid)
def norm1412 : NormCertificate := Strichartz.RadialFast30.norm1412.slow
theorem norm1412_valid : norm1412.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1412.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1412 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1412_valid)
def norm1413 : NormCertificate := Strichartz.RadialFast30.norm1413.slow
theorem norm1413_valid : norm1413.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1413.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1413 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1413_valid)
def norm1414 : NormCertificate := Strichartz.RadialFast30.norm1414.slow
theorem norm1414_valid : norm1414.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1414.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1414 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1414_valid)
def norm1415 : NormCertificate := Strichartz.RadialFast30.norm1415.slow
theorem norm1415_valid : norm1415.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1415.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1415 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1415_valid)
def norm1416 : NormCertificate := Strichartz.RadialFast30.norm1416.slow
theorem norm1416_valid : norm1416.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1416.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1416 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1416_valid)
def norm1417 : NormCertificate := Strichartz.RadialFast30.norm1417.slow
theorem norm1417_valid : norm1417.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1417.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1417 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1417_valid)
def norm1418 : NormCertificate := Strichartz.RadialFast30.norm1418.slow
theorem norm1418_valid : norm1418.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1418.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1418 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1418_valid)
def norm1419 : NormCertificate := Strichartz.RadialFast30.norm1419.slow
theorem norm1419_valid : norm1419.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1419.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1419 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1419_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
