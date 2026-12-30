module

public import Strichartz.RadialFast30Batch119
import all Strichartz.RadialFast30Batch119
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1190 : NormCertificate := Strichartz.RadialFast30.norm1190.slow
theorem norm1190_valid : norm1190.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1190.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1190 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1190_valid)
def norm1191 : NormCertificate := Strichartz.RadialFast30.norm1191.slow
theorem norm1191_valid : norm1191.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1191.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1191 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm1191_valid)
def norm1192 : NormCertificate := Strichartz.RadialFast30.norm1192.slow
theorem norm1192_valid : norm1192.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1192.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1192 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1192_valid)
def norm1193 : NormCertificate := Strichartz.RadialFast30.norm1193.slow
theorem norm1193_valid : norm1193.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1193.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1193 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1193_valid)
def norm1194 : NormCertificate := Strichartz.RadialFast30.norm1194.slow
theorem norm1194_valid : norm1194.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1194.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1194 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1194_valid)
def norm1195 : NormCertificate := Strichartz.RadialFast30.norm1195.slow
theorem norm1195_valid : norm1195.Valid arc028 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1195.Valid a) fast_arc028)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1195 Strichartz.RadialFast30.arc028 Strichartz.RadialFast30.norm1195_valid)
def norm1196 : NormCertificate := Strichartz.RadialFast30.norm1196.slow
theorem norm1196_valid : norm1196.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1196.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1196 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1196_valid)
def norm1197 : NormCertificate := Strichartz.RadialFast30.norm1197.slow
theorem norm1197_valid : norm1197.Valid arc030 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1197.Valid a) fast_arc030)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1197 Strichartz.RadialFast30.arc030 Strichartz.RadialFast30.norm1197_valid)
def norm1198 : NormCertificate := Strichartz.RadialFast30.norm1198.slow
theorem norm1198_valid : norm1198.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1198.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1198 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1198_valid)
def norm1199 : NormCertificate := Strichartz.RadialFast30.norm1199.slow
theorem norm1199_valid : norm1199.Valid arc032 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1199.Valid a) fast_arc032)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1199 Strichartz.RadialFast30.arc032 Strichartz.RadialFast30.norm1199_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
