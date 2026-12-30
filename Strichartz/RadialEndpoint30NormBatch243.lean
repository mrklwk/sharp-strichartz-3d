module

public import Strichartz.RadialFast30Batch243
import all Strichartz.RadialFast30Batch243
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2430 : NormCertificate := Strichartz.RadialFast30.norm2430.slow
theorem norm2430_valid : norm2430.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2430.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2430 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2430_valid)
def norm2431 : NormCertificate := Strichartz.RadialFast30.norm2431.slow
theorem norm2431_valid : norm2431.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2431.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2431 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2431_valid)
def norm2432 : NormCertificate := Strichartz.RadialFast30.norm2432.slow
theorem norm2432_valid : norm2432.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2432.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2432 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2432_valid)
def norm2433 : NormCertificate := Strichartz.RadialFast30.norm2433.slow
theorem norm2433_valid : norm2433.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2433.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2433 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2433_valid)
def norm2434 : NormCertificate := Strichartz.RadialFast30.norm2434.slow
theorem norm2434_valid : norm2434.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2434.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2434 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2434_valid)
def norm2435 : NormCertificate := Strichartz.RadialFast30.norm2435.slow
theorem norm2435_valid : norm2435.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2435.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2435 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2435_valid)
def norm2436 : NormCertificate := Strichartz.RadialFast30.norm2436.slow
theorem norm2436_valid : norm2436.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2436.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2436 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2436_valid)
def norm2437 : NormCertificate := Strichartz.RadialFast30.norm2437.slow
theorem norm2437_valid : norm2437.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2437.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2437 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2437_valid)
def norm2438 : NormCertificate := Strichartz.RadialFast30.norm2438.slow
theorem norm2438_valid : norm2438.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2438.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2438 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2438_valid)
def norm2439 : NormCertificate := Strichartz.RadialFast30.norm2439.slow
theorem norm2439_valid : norm2439.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2439.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2439 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2439_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
