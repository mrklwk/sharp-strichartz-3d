module

public import Strichartz.RadialFast30Batch239
import all Strichartz.RadialFast30Batch239
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2390 : NormCertificate := Strichartz.RadialFast30.norm2390.slow
theorem norm2390_valid : norm2390.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2390.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2390 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2390_valid)
def norm2391 : NormCertificate := Strichartz.RadialFast30.norm2391.slow
theorem norm2391_valid : norm2391.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2391.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2391 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2391_valid)
def norm2392 : NormCertificate := Strichartz.RadialFast30.norm2392.slow
theorem norm2392_valid : norm2392.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2392.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2392 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2392_valid)
def norm2393 : NormCertificate := Strichartz.RadialFast30.norm2393.slow
theorem norm2393_valid : norm2393.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2393.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2393 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2393_valid)
def norm2394 : NormCertificate := Strichartz.RadialFast30.norm2394.slow
theorem norm2394_valid : norm2394.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2394.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2394 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2394_valid)
def norm2395 : NormCertificate := Strichartz.RadialFast30.norm2395.slow
theorem norm2395_valid : norm2395.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2395.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2395 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2395_valid)
def norm2396 : NormCertificate := Strichartz.RadialFast30.norm2396.slow
theorem norm2396_valid : norm2396.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2396.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2396 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2396_valid)
def norm2397 : NormCertificate := Strichartz.RadialFast30.norm2397.slow
theorem norm2397_valid : norm2397.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2397.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2397 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2397_valid)
def norm2398 : NormCertificate := Strichartz.RadialFast30.norm2398.slow
theorem norm2398_valid : norm2398.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2398.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2398 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm2398_valid)
def norm2399 : NormCertificate := Strichartz.RadialFast30.norm2399.slow
theorem norm2399_valid : norm2399.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2399.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2399 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2399_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
