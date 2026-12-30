module

public import Strichartz.RadialFast30Batch112
import all Strichartz.RadialFast30Batch112
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1120 : NormCertificate := Strichartz.RadialFast30.norm1120.slow
theorem norm1120_valid : norm1120.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1120.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1120 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1120_valid)
def norm1121 : NormCertificate := Strichartz.RadialFast30.norm1121.slow
theorem norm1121_valid : norm1121.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1121.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1121 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm1121_valid)
def norm1122 : NormCertificate := Strichartz.RadialFast30.norm1122.slow
theorem norm1122_valid : norm1122.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1122.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1122 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1122_valid)
def norm1123 : NormCertificate := Strichartz.RadialFast30.norm1123.slow
theorem norm1123_valid : norm1123.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1123.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1123 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1123_valid)
def norm1124 : NormCertificate := Strichartz.RadialFast30.norm1124.slow
theorem norm1124_valid : norm1124.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1124.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1124 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1124_valid)
def norm1125 : NormCertificate := Strichartz.RadialFast30.norm1125.slow
theorem norm1125_valid : norm1125.Valid arc028 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1125.Valid a) fast_arc028)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1125 Strichartz.RadialFast30.arc028 Strichartz.RadialFast30.norm1125_valid)
def norm1126 : NormCertificate := Strichartz.RadialFast30.norm1126.slow
theorem norm1126_valid : norm1126.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1126.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1126 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1126_valid)
def norm1127 : NormCertificate := Strichartz.RadialFast30.norm1127.slow
theorem norm1127_valid : norm1127.Valid arc030 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1127.Valid a) fast_arc030)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1127 Strichartz.RadialFast30.arc030 Strichartz.RadialFast30.norm1127_valid)
def norm1128 : NormCertificate := Strichartz.RadialFast30.norm1128.slow
theorem norm1128_valid : norm1128.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1128.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1128 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1128_valid)
def norm1129 : NormCertificate := Strichartz.RadialFast30.norm1129.slow
theorem norm1129_valid : norm1129.Valid arc032 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1129.Valid a) fast_arc032)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1129 Strichartz.RadialFast30.arc032 Strichartz.RadialFast30.norm1129_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
