module

public import Strichartz.RadialFast30Batch244
import all Strichartz.RadialFast30Batch244
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2440 : NormCertificate := Strichartz.RadialFast30.norm2440.slow
theorem norm2440_valid : norm2440.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2440.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2440 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2440_valid)
def norm2441 : NormCertificate := Strichartz.RadialFast30.norm2441.slow
theorem norm2441_valid : norm2441.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2441.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2441 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2441_valid)
def norm2442 : NormCertificate := Strichartz.RadialFast30.norm2442.slow
theorem norm2442_valid : norm2442.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2442.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2442 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2442_valid)
def norm2443 : NormCertificate := Strichartz.RadialFast30.norm2443.slow
theorem norm2443_valid : norm2443.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2443.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2443 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2443_valid)
def norm2444 : NormCertificate := Strichartz.RadialFast30.norm2444.slow
theorem norm2444_valid : norm2444.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2444.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2444 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2444_valid)
def norm2445 : NormCertificate := Strichartz.RadialFast30.norm2445.slow
theorem norm2445_valid : norm2445.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2445.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2445 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2445_valid)
def norm2446 : NormCertificate := Strichartz.RadialFast30.norm2446.slow
theorem norm2446_valid : norm2446.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2446.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2446 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2446_valid)
def norm2447 : NormCertificate := Strichartz.RadialFast30.norm2447.slow
theorem norm2447_valid : norm2447.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2447.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2447 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2447_valid)
def norm2448 : NormCertificate := Strichartz.RadialFast30.norm2448.slow
theorem norm2448_valid : norm2448.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2448.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2448 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2448_valid)
def norm2449 : NormCertificate := Strichartz.RadialFast30.norm2449.slow
theorem norm2449_valid : norm2449.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2449.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2449 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2449_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
