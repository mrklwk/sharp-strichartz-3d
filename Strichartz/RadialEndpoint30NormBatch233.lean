module

public import Strichartz.RadialFast30Batch233
import all Strichartz.RadialFast30Batch233
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2330 : NormCertificate := Strichartz.RadialFast30.norm2330.slow
theorem norm2330_valid : norm2330.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2330.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2330 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2330_valid)
def norm2331 : NormCertificate := Strichartz.RadialFast30.norm2331.slow
theorem norm2331_valid : norm2331.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2331.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2331 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2331_valid)
def norm2332 : NormCertificate := Strichartz.RadialFast30.norm2332.slow
theorem norm2332_valid : norm2332.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2332.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2332 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2332_valid)
def norm2333 : NormCertificate := Strichartz.RadialFast30.norm2333.slow
theorem norm2333_valid : norm2333.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2333.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2333 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2333_valid)
def norm2334 : NormCertificate := Strichartz.RadialFast30.norm2334.slow
theorem norm2334_valid : norm2334.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2334.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2334 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2334_valid)
def norm2335 : NormCertificate := Strichartz.RadialFast30.norm2335.slow
theorem norm2335_valid : norm2335.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2335.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2335 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2335_valid)
def norm2336 : NormCertificate := Strichartz.RadialFast30.norm2336.slow
theorem norm2336_valid : norm2336.Valid arc011 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2336.Valid a) fast_arc011)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2336 Strichartz.RadialFast30.arc011 Strichartz.RadialFast30.norm2336_valid)
def norm2337 : NormCertificate := Strichartz.RadialFast30.norm2337.slow
theorem norm2337_valid : norm2337.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2337.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2337 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2337_valid)
def norm2338 : NormCertificate := Strichartz.RadialFast30.norm2338.slow
theorem norm2338_valid : norm2338.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2338.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2338 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2338_valid)
def norm2339 : NormCertificate := Strichartz.RadialFast30.norm2339.slow
theorem norm2339_valid : norm2339.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2339.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2339 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2339_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
