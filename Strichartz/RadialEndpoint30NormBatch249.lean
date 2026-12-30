module

public import Strichartz.RadialFast30Batch249
import all Strichartz.RadialFast30Batch249
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2490 : NormCertificate := Strichartz.RadialFast30.norm2490.slow
theorem norm2490_valid : norm2490.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2490.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2490 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2490_valid)
def norm2491 : NormCertificate := Strichartz.RadialFast30.norm2491.slow
theorem norm2491_valid : norm2491.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2491.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2491 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2491_valid)
def norm2492 : NormCertificate := Strichartz.RadialFast30.norm2492.slow
theorem norm2492_valid : norm2492.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2492.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2492 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2492_valid)
def norm2493 : NormCertificate := Strichartz.RadialFast30.norm2493.slow
theorem norm2493_valid : norm2493.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2493.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2493 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2493_valid)
def norm2494 : NormCertificate := Strichartz.RadialFast30.norm2494.slow
theorem norm2494_valid : norm2494.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2494.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2494 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2494_valid)
def norm2495 : NormCertificate := Strichartz.RadialFast30.norm2495.slow
theorem norm2495_valid : norm2495.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2495.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2495 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2495_valid)
def norm2496 : NormCertificate := Strichartz.RadialFast30.norm2496.slow
theorem norm2496_valid : norm2496.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2496.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2496 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2496_valid)
def norm2497 : NormCertificate := Strichartz.RadialFast30.norm2497.slow
theorem norm2497_valid : norm2497.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2497.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2497 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2497_valid)
def norm2498 : NormCertificate := Strichartz.RadialFast30.norm2498.slow
theorem norm2498_valid : norm2498.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2498.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2498 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2498_valid)
def norm2499 : NormCertificate := Strichartz.RadialFast30.norm2499.slow
theorem norm2499_valid : norm2499.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2499.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2499 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2499_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
