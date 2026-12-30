module

public import Strichartz.RadialFast30Batch153
import all Strichartz.RadialFast30Batch153
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1530 : NormCertificate := Strichartz.RadialFast30.norm1530.slow
theorem norm1530_valid : norm1530.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1530.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1530 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1530_valid)
def norm1531 : NormCertificate := Strichartz.RadialFast30.norm1531.slow
theorem norm1531_valid : norm1531.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1531.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1531 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1531_valid)
def norm1532 : NormCertificate := Strichartz.RadialFast30.norm1532.slow
theorem norm1532_valid : norm1532.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1532.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1532 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1532_valid)
def norm1533 : NormCertificate := Strichartz.RadialFast30.norm1533.slow
theorem norm1533_valid : norm1533.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1533.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1533 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1533_valid)
def norm1534 : NormCertificate := Strichartz.RadialFast30.norm1534.slow
theorem norm1534_valid : norm1534.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1534.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1534 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1534_valid)
def norm1535 : NormCertificate := Strichartz.RadialFast30.norm1535.slow
theorem norm1535_valid : norm1535.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1535.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1535 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1535_valid)
def norm1536 : NormCertificate := Strichartz.RadialFast30.norm1536.slow
theorem norm1536_valid : norm1536.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1536.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1536 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1536_valid)
def norm1537 : NormCertificate := Strichartz.RadialFast30.norm1537.slow
theorem norm1537_valid : norm1537.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1537.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1537 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1537_valid)
def norm1538 : NormCertificate := Strichartz.RadialFast30.norm1538.slow
theorem norm1538_valid : norm1538.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1538.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1538 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1538_valid)
def norm1539 : NormCertificate := Strichartz.RadialFast30.norm1539.slow
theorem norm1539_valid : norm1539.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1539.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1539 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1539_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
