module

public import Strichartz.RadialFast30Batch248
import all Strichartz.RadialFast30Batch248
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2480 : NormCertificate := Strichartz.RadialFast30.norm2480.slow
theorem norm2480_valid : norm2480.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2480.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2480 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2480_valid)
def norm2481 : NormCertificate := Strichartz.RadialFast30.norm2481.slow
theorem norm2481_valid : norm2481.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2481.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2481 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2481_valid)
def norm2482 : NormCertificate := Strichartz.RadialFast30.norm2482.slow
theorem norm2482_valid : norm2482.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2482.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2482 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2482_valid)
def norm2483 : NormCertificate := Strichartz.RadialFast30.norm2483.slow
theorem norm2483_valid : norm2483.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2483.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2483 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2483_valid)
def norm2484 : NormCertificate := Strichartz.RadialFast30.norm2484.slow
theorem norm2484_valid : norm2484.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2484.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2484 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2484_valid)
def norm2485 : NormCertificate := Strichartz.RadialFast30.norm2485.slow
theorem norm2485_valid : norm2485.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2485.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2485 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2485_valid)
def norm2486 : NormCertificate := Strichartz.RadialFast30.norm2486.slow
theorem norm2486_valid : norm2486.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2486.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2486 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2486_valid)
def norm2487 : NormCertificate := Strichartz.RadialFast30.norm2487.slow
theorem norm2487_valid : norm2487.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2487.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2487 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2487_valid)
def norm2488 : NormCertificate := Strichartz.RadialFast30.norm2488.slow
theorem norm2488_valid : norm2488.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2488.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2488 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2488_valid)
def norm2489 : NormCertificate := Strichartz.RadialFast30.norm2489.slow
theorem norm2489_valid : norm2489.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2489.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2489 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2489_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
