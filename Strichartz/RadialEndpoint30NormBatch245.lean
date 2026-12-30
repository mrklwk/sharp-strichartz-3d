module

public import Strichartz.RadialFast30Batch245
import all Strichartz.RadialFast30Batch245
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2450 : NormCertificate := Strichartz.RadialFast30.norm2450.slow
theorem norm2450_valid : norm2450.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2450.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2450 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2450_valid)
def norm2451 : NormCertificate := Strichartz.RadialFast30.norm2451.slow
theorem norm2451_valid : norm2451.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2451.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2451 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2451_valid)
def norm2452 : NormCertificate := Strichartz.RadialFast30.norm2452.slow
theorem norm2452_valid : norm2452.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2452.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2452 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2452_valid)
def norm2453 : NormCertificate := Strichartz.RadialFast30.norm2453.slow
theorem norm2453_valid : norm2453.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2453.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2453 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2453_valid)
def norm2454 : NormCertificate := Strichartz.RadialFast30.norm2454.slow
theorem norm2454_valid : norm2454.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2454.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2454 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm2454_valid)
def norm2455 : NormCertificate := Strichartz.RadialFast30.norm2455.slow
theorem norm2455_valid : norm2455.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2455.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2455 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2455_valid)
def norm2456 : NormCertificate := Strichartz.RadialFast30.norm2456.slow
theorem norm2456_valid : norm2456.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2456.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2456 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2456_valid)
def norm2457 : NormCertificate := Strichartz.RadialFast30.norm2457.slow
theorem norm2457_valid : norm2457.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2457.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2457 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2457_valid)
def norm2458 : NormCertificate := Strichartz.RadialFast30.norm2458.slow
theorem norm2458_valid : norm2458.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2458.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2458 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2458_valid)
def norm2459 : NormCertificate := Strichartz.RadialFast30.norm2459.slow
theorem norm2459_valid : norm2459.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2459.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2459 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2459_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
