module

public import Strichartz.RadialFast30Batch240
import all Strichartz.RadialFast30Batch240
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2400 : NormCertificate := Strichartz.RadialFast30.norm2400.slow
theorem norm2400_valid : norm2400.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2400.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2400 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2400_valid)
def norm2401 : NormCertificate := Strichartz.RadialFast30.norm2401.slow
theorem norm2401_valid : norm2401.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2401.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2401 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2401_valid)
def norm2402 : NormCertificate := Strichartz.RadialFast30.norm2402.slow
theorem norm2402_valid : norm2402.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2402.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2402 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2402_valid)
def norm2403 : NormCertificate := Strichartz.RadialFast30.norm2403.slow
theorem norm2403_valid : norm2403.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2403.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2403 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2403_valid)
def norm2404 : NormCertificate := Strichartz.RadialFast30.norm2404.slow
theorem norm2404_valid : norm2404.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2404.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2404 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2404_valid)
def norm2405 : NormCertificate := Strichartz.RadialFast30.norm2405.slow
theorem norm2405_valid : norm2405.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2405.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2405 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2405_valid)
def norm2406 : NormCertificate := Strichartz.RadialFast30.norm2406.slow
theorem norm2406_valid : norm2406.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2406.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2406 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2406_valid)
def norm2407 : NormCertificate := Strichartz.RadialFast30.norm2407.slow
theorem norm2407_valid : norm2407.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2407.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2407 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2407_valid)
def norm2408 : NormCertificate := Strichartz.RadialFast30.norm2408.slow
theorem norm2408_valid : norm2408.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2408.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2408 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2408_valid)
def norm2409 : NormCertificate := Strichartz.RadialFast30.norm2409.slow
theorem norm2409_valid : norm2409.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2409.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2409 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2409_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
