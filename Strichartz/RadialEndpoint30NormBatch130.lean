module

public import Strichartz.RadialFast30Batch130
import all Strichartz.RadialFast30Batch130
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1300 : NormCertificate := Strichartz.RadialFast30.norm1300.slow
theorem norm1300_valid : norm1300.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1300.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1300 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1300_valid)
def norm1301 : NormCertificate := Strichartz.RadialFast30.norm1301.slow
theorem norm1301_valid : norm1301.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1301.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1301 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1301_valid)
def norm1302 : NormCertificate := Strichartz.RadialFast30.norm1302.slow
theorem norm1302_valid : norm1302.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1302.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1302 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1302_valid)
def norm1303 : NormCertificate := Strichartz.RadialFast30.norm1303.slow
theorem norm1303_valid : norm1303.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1303.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1303 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1303_valid)
def norm1304 : NormCertificate := Strichartz.RadialFast30.norm1304.slow
theorem norm1304_valid : norm1304.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1304.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1304 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1304_valid)
def norm1305 : NormCertificate := Strichartz.RadialFast30.norm1305.slow
theorem norm1305_valid : norm1305.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1305.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1305 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1305_valid)
def norm1306 : NormCertificate := Strichartz.RadialFast30.norm1306.slow
theorem norm1306_valid : norm1306.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1306.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1306 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1306_valid)
def norm1307 : NormCertificate := Strichartz.RadialFast30.norm1307.slow
theorem norm1307_valid : norm1307.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1307.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1307 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1307_valid)
def norm1308 : NormCertificate := Strichartz.RadialFast30.norm1308.slow
theorem norm1308_valid : norm1308.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1308.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1308 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1308_valid)
def norm1309 : NormCertificate := Strichartz.RadialFast30.norm1309.slow
theorem norm1309_valid : norm1309.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1309.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1309 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1309_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
