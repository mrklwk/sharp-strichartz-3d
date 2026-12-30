module

public import Strichartz.RadialFast30Batch150
import all Strichartz.RadialFast30Batch150
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1500 : NormCertificate := Strichartz.RadialFast30.norm1500.slow
theorem norm1500_valid : norm1500.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1500.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1500 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1500_valid)
def norm1501 : NormCertificate := Strichartz.RadialFast30.norm1501.slow
theorem norm1501_valid : norm1501.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1501.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1501 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1501_valid)
def norm1502 : NormCertificate := Strichartz.RadialFast30.norm1502.slow
theorem norm1502_valid : norm1502.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1502.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1502 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1502_valid)
def norm1503 : NormCertificate := Strichartz.RadialFast30.norm1503.slow
theorem norm1503_valid : norm1503.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1503.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1503 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1503_valid)
def norm1504 : NormCertificate := Strichartz.RadialFast30.norm1504.slow
theorem norm1504_valid : norm1504.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1504.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1504 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1504_valid)
def norm1505 : NormCertificate := Strichartz.RadialFast30.norm1505.slow
theorem norm1505_valid : norm1505.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1505.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1505 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1505_valid)
def norm1506 : NormCertificate := Strichartz.RadialFast30.norm1506.slow
theorem norm1506_valid : norm1506.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1506.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1506 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1506_valid)
def norm1507 : NormCertificate := Strichartz.RadialFast30.norm1507.slow
theorem norm1507_valid : norm1507.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1507.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1507 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1507_valid)
def norm1508 : NormCertificate := Strichartz.RadialFast30.norm1508.slow
theorem norm1508_valid : norm1508.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1508.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1508 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1508_valid)
def norm1509 : NormCertificate := Strichartz.RadialFast30.norm1509.slow
theorem norm1509_valid : norm1509.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1509.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1509 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1509_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
