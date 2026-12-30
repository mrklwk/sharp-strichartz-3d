module

public import Strichartz.RadialFast30Batch231
import all Strichartz.RadialFast30Batch231
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2310 : NormCertificate := Strichartz.RadialFast30.norm2310.slow
theorem norm2310_valid : norm2310.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2310.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2310 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2310_valid)
def norm2311 : NormCertificate := Strichartz.RadialFast30.norm2311.slow
theorem norm2311_valid : norm2311.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2311.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2311 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2311_valid)
def norm2312 : NormCertificate := Strichartz.RadialFast30.norm2312.slow
theorem norm2312_valid : norm2312.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2312.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2312 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2312_valid)
def norm2313 : NormCertificate := Strichartz.RadialFast30.norm2313.slow
theorem norm2313_valid : norm2313.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2313.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2313 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2313_valid)
def norm2314 : NormCertificate := Strichartz.RadialFast30.norm2314.slow
theorem norm2314_valid : norm2314.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2314.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2314 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2314_valid)
def norm2315 : NormCertificate := Strichartz.RadialFast30.norm2315.slow
theorem norm2315_valid : norm2315.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2315.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2315 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2315_valid)
def norm2316 : NormCertificate := Strichartz.RadialFast30.norm2316.slow
theorem norm2316_valid : norm2316.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2316.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2316 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2316_valid)
def norm2317 : NormCertificate := Strichartz.RadialFast30.norm2317.slow
theorem norm2317_valid : norm2317.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2317.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2317 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2317_valid)
def norm2318 : NormCertificate := Strichartz.RadialFast30.norm2318.slow
theorem norm2318_valid : norm2318.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2318.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2318 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2318_valid)
def norm2319 : NormCertificate := Strichartz.RadialFast30.norm2319.slow
theorem norm2319_valid : norm2319.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2319.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2319 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2319_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
