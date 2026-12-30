module

public import Strichartz.RadialFast30Batch235
import all Strichartz.RadialFast30Batch235
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2350 : NormCertificate := Strichartz.RadialFast30.norm2350.slow
theorem norm2350_valid : norm2350.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2350.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2350 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2350_valid)
def norm2351 : NormCertificate := Strichartz.RadialFast30.norm2351.slow
theorem norm2351_valid : norm2351.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2351.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2351 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2351_valid)
def norm2352 : NormCertificate := Strichartz.RadialFast30.norm2352.slow
theorem norm2352_valid : norm2352.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2352.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2352 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2352_valid)
def norm2353 : NormCertificate := Strichartz.RadialFast30.norm2353.slow
theorem norm2353_valid : norm2353.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2353.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2353 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2353_valid)
def norm2354 : NormCertificate := Strichartz.RadialFast30.norm2354.slow
theorem norm2354_valid : norm2354.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2354.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2354 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2354_valid)
def norm2355 : NormCertificate := Strichartz.RadialFast30.norm2355.slow
theorem norm2355_valid : norm2355.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2355.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2355 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2355_valid)
def norm2356 : NormCertificate := Strichartz.RadialFast30.norm2356.slow
theorem norm2356_valid : norm2356.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2356.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2356 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2356_valid)
def norm2357 : NormCertificate := Strichartz.RadialFast30.norm2357.slow
theorem norm2357_valid : norm2357.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2357.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2357 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2357_valid)
def norm2358 : NormCertificate := Strichartz.RadialFast30.norm2358.slow
theorem norm2358_valid : norm2358.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2358.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2358 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2358_valid)
def norm2359 : NormCertificate := Strichartz.RadialFast30.norm2359.slow
theorem norm2359_valid : norm2359.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2359.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2359 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2359_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
