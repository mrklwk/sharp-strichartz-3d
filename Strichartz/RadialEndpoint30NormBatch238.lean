module

public import Strichartz.RadialFast30Batch238
import all Strichartz.RadialFast30Batch238
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2380 : NormCertificate := Strichartz.RadialFast30.norm2380.slow
theorem norm2380_valid : norm2380.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2380.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2380 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2380_valid)
def norm2381 : NormCertificate := Strichartz.RadialFast30.norm2381.slow
theorem norm2381_valid : norm2381.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2381.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2381 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2381_valid)
def norm2382 : NormCertificate := Strichartz.RadialFast30.norm2382.slow
theorem norm2382_valid : norm2382.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2382.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2382 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2382_valid)
def norm2383 : NormCertificate := Strichartz.RadialFast30.norm2383.slow
theorem norm2383_valid : norm2383.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2383.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2383 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2383_valid)
def norm2384 : NormCertificate := Strichartz.RadialFast30.norm2384.slow
theorem norm2384_valid : norm2384.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2384.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2384 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2384_valid)
def norm2385 : NormCertificate := Strichartz.RadialFast30.norm2385.slow
theorem norm2385_valid : norm2385.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2385.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2385 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2385_valid)
def norm2386 : NormCertificate := Strichartz.RadialFast30.norm2386.slow
theorem norm2386_valid : norm2386.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2386.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2386 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2386_valid)
def norm2387 : NormCertificate := Strichartz.RadialFast30.norm2387.slow
theorem norm2387_valid : norm2387.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2387.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2387 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2387_valid)
def norm2388 : NormCertificate := Strichartz.RadialFast30.norm2388.slow
theorem norm2388_valid : norm2388.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2388.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2388 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2388_valid)
def norm2389 : NormCertificate := Strichartz.RadialFast30.norm2389.slow
theorem norm2389_valid : norm2389.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2389.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2389 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2389_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
