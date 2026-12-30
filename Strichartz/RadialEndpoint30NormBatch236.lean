module

public import Strichartz.RadialFast30Batch236
import all Strichartz.RadialFast30Batch236
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2360 : NormCertificate := Strichartz.RadialFast30.norm2360.slow
theorem norm2360_valid : norm2360.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2360.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2360 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2360_valid)
def norm2361 : NormCertificate := Strichartz.RadialFast30.norm2361.slow
theorem norm2361_valid : norm2361.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2361.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2361 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2361_valid)
def norm2362 : NormCertificate := Strichartz.RadialFast30.norm2362.slow
theorem norm2362_valid : norm2362.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2362.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2362 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2362_valid)
def norm2363 : NormCertificate := Strichartz.RadialFast30.norm2363.slow
theorem norm2363_valid : norm2363.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2363.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2363 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2363_valid)
def norm2364 : NormCertificate := Strichartz.RadialFast30.norm2364.slow
theorem norm2364_valid : norm2364.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2364.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2364 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2364_valid)
def norm2365 : NormCertificate := Strichartz.RadialFast30.norm2365.slow
theorem norm2365_valid : norm2365.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2365.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2365 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2365_valid)
def norm2366 : NormCertificate := Strichartz.RadialFast30.norm2366.slow
theorem norm2366_valid : norm2366.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2366.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2366 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2366_valid)
def norm2367 : NormCertificate := Strichartz.RadialFast30.norm2367.slow
theorem norm2367_valid : norm2367.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2367.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2367 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2367_valid)
def norm2368 : NormCertificate := Strichartz.RadialFast30.norm2368.slow
theorem norm2368_valid : norm2368.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2368.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2368 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2368_valid)
def norm2369 : NormCertificate := Strichartz.RadialFast30.norm2369.slow
theorem norm2369_valid : norm2369.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2369.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2369 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2369_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
