module

public import Strichartz.RadialFast30Batch127
import all Strichartz.RadialFast30Batch127
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1270 : NormCertificate := Strichartz.RadialFast30.norm1270.slow
theorem norm1270_valid : norm1270.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1270.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1270 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1270_valid)
def norm1271 : NormCertificate := Strichartz.RadialFast30.norm1271.slow
theorem norm1271_valid : norm1271.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1271.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1271 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1271_valid)
def norm1272 : NormCertificate := Strichartz.RadialFast30.norm1272.slow
theorem norm1272_valid : norm1272.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1272.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1272 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1272_valid)
def norm1273 : NormCertificate := Strichartz.RadialFast30.norm1273.slow
theorem norm1273_valid : norm1273.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1273.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1273 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm1273_valid)
def norm1274 : NormCertificate := Strichartz.RadialFast30.norm1274.slow
theorem norm1274_valid : norm1274.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1274.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1274 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1274_valid)
def norm1275 : NormCertificate := Strichartz.RadialFast30.norm1275.slow
theorem norm1275_valid : norm1275.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1275.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1275 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1275_valid)
def norm1276 : NormCertificate := Strichartz.RadialFast30.norm1276.slow
theorem norm1276_valid : norm1276.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1276.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1276 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1276_valid)
def norm1277 : NormCertificate := Strichartz.RadialFast30.norm1277.slow
theorem norm1277_valid : norm1277.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1277.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1277 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1277_valid)
def norm1278 : NormCertificate := Strichartz.RadialFast30.norm1278.slow
theorem norm1278_valid : norm1278.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1278.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1278 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1278_valid)
def norm1279 : NormCertificate := Strichartz.RadialFast30.norm1279.slow
theorem norm1279_valid : norm1279.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1279.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1279 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1279_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
