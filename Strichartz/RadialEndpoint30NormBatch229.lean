module

public import Strichartz.RadialFast30Batch229
import all Strichartz.RadialFast30Batch229
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2290 : NormCertificate := Strichartz.RadialFast30.norm2290.slow
theorem norm2290_valid : norm2290.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2290.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2290 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2290_valid)
def norm2291 : NormCertificate := Strichartz.RadialFast30.norm2291.slow
theorem norm2291_valid : norm2291.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2291.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2291 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2291_valid)
def norm2292 : NormCertificate := Strichartz.RadialFast30.norm2292.slow
theorem norm2292_valid : norm2292.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2292.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2292 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2292_valid)
def norm2293 : NormCertificate := Strichartz.RadialFast30.norm2293.slow
theorem norm2293_valid : norm2293.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2293.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2293 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2293_valid)
def norm2294 : NormCertificate := Strichartz.RadialFast30.norm2294.slow
theorem norm2294_valid : norm2294.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2294.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2294 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2294_valid)
def norm2295 : NormCertificate := Strichartz.RadialFast30.norm2295.slow
theorem norm2295_valid : norm2295.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2295.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2295 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2295_valid)
def norm2296 : NormCertificate := Strichartz.RadialFast30.norm2296.slow
theorem norm2296_valid : norm2296.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2296.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2296 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2296_valid)
def norm2297 : NormCertificate := Strichartz.RadialFast30.norm2297.slow
theorem norm2297_valid : norm2297.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2297.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2297 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2297_valid)
def norm2298 : NormCertificate := Strichartz.RadialFast30.norm2298.slow
theorem norm2298_valid : norm2298.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2298.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2298 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2298_valid)
def norm2299 : NormCertificate := Strichartz.RadialFast30.norm2299.slow
theorem norm2299_valid : norm2299.Valid arc011 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2299.Valid a) fast_arc011)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2299 Strichartz.RadialFast30.arc011 Strichartz.RadialFast30.norm2299_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
