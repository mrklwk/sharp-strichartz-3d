module

public import Strichartz.RadialFast30Batch246
import all Strichartz.RadialFast30Batch246
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2460 : NormCertificate := Strichartz.RadialFast30.norm2460.slow
theorem norm2460_valid : norm2460.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2460.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2460 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2460_valid)
def norm2461 : NormCertificate := Strichartz.RadialFast30.norm2461.slow
theorem norm2461_valid : norm2461.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2461.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2461 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2461_valid)
def norm2462 : NormCertificate := Strichartz.RadialFast30.norm2462.slow
theorem norm2462_valid : norm2462.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2462.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2462 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2462_valid)
def norm2463 : NormCertificate := Strichartz.RadialFast30.norm2463.slow
theorem norm2463_valid : norm2463.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2463.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2463 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2463_valid)
def norm2464 : NormCertificate := Strichartz.RadialFast30.norm2464.slow
theorem norm2464_valid : norm2464.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2464.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2464 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2464_valid)
def norm2465 : NormCertificate := Strichartz.RadialFast30.norm2465.slow
theorem norm2465_valid : norm2465.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2465.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2465 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2465_valid)
def norm2466 : NormCertificate := Strichartz.RadialFast30.norm2466.slow
theorem norm2466_valid : norm2466.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2466.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2466 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2466_valid)
def norm2467 : NormCertificate := Strichartz.RadialFast30.norm2467.slow
theorem norm2467_valid : norm2467.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2467.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2467 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2467_valid)
def norm2468 : NormCertificate := Strichartz.RadialFast30.norm2468.slow
theorem norm2468_valid : norm2468.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2468.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2468 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2468_valid)
def norm2469 : NormCertificate := Strichartz.RadialFast30.norm2469.slow
theorem norm2469_valid : norm2469.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2469.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2469 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2469_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
