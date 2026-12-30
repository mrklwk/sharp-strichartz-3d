module

public import Strichartz.RadialFast30Batch126
import all Strichartz.RadialFast30Batch126
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1260 : NormCertificate := Strichartz.RadialFast30.norm1260.slow
theorem norm1260_valid : norm1260.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1260.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1260 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1260_valid)
def norm1261 : NormCertificate := Strichartz.RadialFast30.norm1261.slow
theorem norm1261_valid : norm1261.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1261.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1261 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1261_valid)
def norm1262 : NormCertificate := Strichartz.RadialFast30.norm1262.slow
theorem norm1262_valid : norm1262.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1262.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1262 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1262_valid)
def norm1263 : NormCertificate := Strichartz.RadialFast30.norm1263.slow
theorem norm1263_valid : norm1263.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1263.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1263 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1263_valid)
def norm1264 : NormCertificate := Strichartz.RadialFast30.norm1264.slow
theorem norm1264_valid : norm1264.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1264.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1264 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1264_valid)
def norm1265 : NormCertificate := Strichartz.RadialFast30.norm1265.slow
theorem norm1265_valid : norm1265.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1265.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1265 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1265_valid)
def norm1266 : NormCertificate := Strichartz.RadialFast30.norm1266.slow
theorem norm1266_valid : norm1266.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1266.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1266 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1266_valid)
def norm1267 : NormCertificate := Strichartz.RadialFast30.norm1267.slow
theorem norm1267_valid : norm1267.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1267.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1267 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1267_valid)
def norm1268 : NormCertificate := Strichartz.RadialFast30.norm1268.slow
theorem norm1268_valid : norm1268.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1268.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1268 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1268_valid)
def norm1269 : NormCertificate := Strichartz.RadialFast30.norm1269.slow
theorem norm1269_valid : norm1269.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1269.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1269 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1269_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
