module

public import Strichartz.RadialFast30Batch247
import all Strichartz.RadialFast30Batch247
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2470 : NormCertificate := Strichartz.RadialFast30.norm2470.slow
theorem norm2470_valid : norm2470.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2470.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2470 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2470_valid)
def norm2471 : NormCertificate := Strichartz.RadialFast30.norm2471.slow
theorem norm2471_valid : norm2471.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2471.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2471 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2471_valid)
def norm2472 : NormCertificate := Strichartz.RadialFast30.norm2472.slow
theorem norm2472_valid : norm2472.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2472.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2472 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2472_valid)
def norm2473 : NormCertificate := Strichartz.RadialFast30.norm2473.slow
theorem norm2473_valid : norm2473.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2473.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2473 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2473_valid)
def norm2474 : NormCertificate := Strichartz.RadialFast30.norm2474.slow
theorem norm2474_valid : norm2474.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2474.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2474 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2474_valid)
def norm2475 : NormCertificate := Strichartz.RadialFast30.norm2475.slow
theorem norm2475_valid : norm2475.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2475.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2475 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2475_valid)
def norm2476 : NormCertificate := Strichartz.RadialFast30.norm2476.slow
theorem norm2476_valid : norm2476.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2476.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2476 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2476_valid)
def norm2477 : NormCertificate := Strichartz.RadialFast30.norm2477.slow
theorem norm2477_valid : norm2477.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2477.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2477 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2477_valid)
def norm2478 : NormCertificate := Strichartz.RadialFast30.norm2478.slow
theorem norm2478_valid : norm2478.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2478.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2478 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2478_valid)
def norm2479 : NormCertificate := Strichartz.RadialFast30.norm2479.slow
theorem norm2479_valid : norm2479.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2479.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2479 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm2479_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
