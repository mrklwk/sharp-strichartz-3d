module

public import Strichartz.RadialFast30Batch131
import all Strichartz.RadialFast30Batch131
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1310 : NormCertificate := Strichartz.RadialFast30.norm1310.slow
theorem norm1310_valid : norm1310.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1310.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1310 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1310_valid)
def norm1311 : NormCertificate := Strichartz.RadialFast30.norm1311.slow
theorem norm1311_valid : norm1311.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1311.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1311 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1311_valid)
def norm1312 : NormCertificate := Strichartz.RadialFast30.norm1312.slow
theorem norm1312_valid : norm1312.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1312.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1312 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1312_valid)
def norm1313 : NormCertificate := Strichartz.RadialFast30.norm1313.slow
theorem norm1313_valid : norm1313.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1313.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1313 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1313_valid)
def norm1314 : NormCertificate := Strichartz.RadialFast30.norm1314.slow
theorem norm1314_valid : norm1314.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1314.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1314 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1314_valid)
def norm1315 : NormCertificate := Strichartz.RadialFast30.norm1315.slow
theorem norm1315_valid : norm1315.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1315.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1315 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1315_valid)
def norm1316 : NormCertificate := Strichartz.RadialFast30.norm1316.slow
theorem norm1316_valid : norm1316.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1316.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1316 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1316_valid)
def norm1317 : NormCertificate := Strichartz.RadialFast30.norm1317.slow
theorem norm1317_valid : norm1317.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1317.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1317 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1317_valid)
def norm1318 : NormCertificate := Strichartz.RadialFast30.norm1318.slow
theorem norm1318_valid : norm1318.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1318.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1318 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1318_valid)
def norm1319 : NormCertificate := Strichartz.RadialFast30.norm1319.slow
theorem norm1319_valid : norm1319.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1319.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1319 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1319_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
