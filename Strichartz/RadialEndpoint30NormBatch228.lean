module

public import Strichartz.RadialFast30Batch228
import all Strichartz.RadialFast30Batch228
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2280 : NormCertificate := Strichartz.RadialFast30.norm2280.slow
theorem norm2280_valid : norm2280.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2280.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2280 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2280_valid)
def norm2281 : NormCertificate := Strichartz.RadialFast30.norm2281.slow
theorem norm2281_valid : norm2281.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2281.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2281 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2281_valid)
def norm2282 : NormCertificate := Strichartz.RadialFast30.norm2282.slow
theorem norm2282_valid : norm2282.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2282.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2282 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2282_valid)
def norm2283 : NormCertificate := Strichartz.RadialFast30.norm2283.slow
theorem norm2283_valid : norm2283.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2283.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2283 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2283_valid)
def norm2284 : NormCertificate := Strichartz.RadialFast30.norm2284.slow
theorem norm2284_valid : norm2284.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2284.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2284 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2284_valid)
def norm2285 : NormCertificate := Strichartz.RadialFast30.norm2285.slow
theorem norm2285_valid : norm2285.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2285.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2285 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2285_valid)
def norm2286 : NormCertificate := Strichartz.RadialFast30.norm2286.slow
theorem norm2286_valid : norm2286.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2286.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2286 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2286_valid)
def norm2287 : NormCertificate := Strichartz.RadialFast30.norm2287.slow
theorem norm2287_valid : norm2287.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2287.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2287 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2287_valid)
def norm2288 : NormCertificate := Strichartz.RadialFast30.norm2288.slow
theorem norm2288_valid : norm2288.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2288.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2288 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2288_valid)
def norm2289 : NormCertificate := Strichartz.RadialFast30.norm2289.slow
theorem norm2289_valid : norm2289.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2289.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2289 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2289_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
