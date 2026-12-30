module

public import Strichartz.RadialFast30Batch227
import all Strichartz.RadialFast30Batch227
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2270 : NormCertificate := Strichartz.RadialFast30.norm2270.slow
theorem norm2270_valid : norm2270.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2270.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2270 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2270_valid)
def norm2271 : NormCertificate := Strichartz.RadialFast30.norm2271.slow
theorem norm2271_valid : norm2271.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2271.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2271 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2271_valid)
def norm2272 : NormCertificate := Strichartz.RadialFast30.norm2272.slow
theorem norm2272_valid : norm2272.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2272.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2272 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2272_valid)
def norm2273 : NormCertificate := Strichartz.RadialFast30.norm2273.slow
theorem norm2273_valid : norm2273.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2273.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2273 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2273_valid)
def norm2274 : NormCertificate := Strichartz.RadialFast30.norm2274.slow
theorem norm2274_valid : norm2274.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2274.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2274 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2274_valid)
def norm2275 : NormCertificate := Strichartz.RadialFast30.norm2275.slow
theorem norm2275_valid : norm2275.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2275.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2275 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2275_valid)
def norm2276 : NormCertificate := Strichartz.RadialFast30.norm2276.slow
theorem norm2276_valid : norm2276.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2276.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2276 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2276_valid)
def norm2277 : NormCertificate := Strichartz.RadialFast30.norm2277.slow
theorem norm2277_valid : norm2277.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2277.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2277 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2277_valid)
def norm2278 : NormCertificate := Strichartz.RadialFast30.norm2278.slow
theorem norm2278_valid : norm2278.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2278.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2278 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2278_valid)
def norm2279 : NormCertificate := Strichartz.RadialFast30.norm2279.slow
theorem norm2279_valid : norm2279.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2279.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2279 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2279_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
