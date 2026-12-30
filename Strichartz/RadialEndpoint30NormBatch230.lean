module

public import Strichartz.RadialFast30Batch230
import all Strichartz.RadialFast30Batch230
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2300 : NormCertificate := Strichartz.RadialFast30.norm2300.slow
theorem norm2300_valid : norm2300.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2300.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2300 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2300_valid)
def norm2301 : NormCertificate := Strichartz.RadialFast30.norm2301.slow
theorem norm2301_valid : norm2301.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2301.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2301 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2301_valid)
def norm2302 : NormCertificate := Strichartz.RadialFast30.norm2302.slow
theorem norm2302_valid : norm2302.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2302.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2302 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2302_valid)
def norm2303 : NormCertificate := Strichartz.RadialFast30.norm2303.slow
theorem norm2303_valid : norm2303.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2303.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2303 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2303_valid)
def norm2304 : NormCertificate := Strichartz.RadialFast30.norm2304.slow
theorem norm2304_valid : norm2304.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2304.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2304 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2304_valid)
def norm2305 : NormCertificate := Strichartz.RadialFast30.norm2305.slow
theorem norm2305_valid : norm2305.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2305.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2305 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2305_valid)
def norm2306 : NormCertificate := Strichartz.RadialFast30.norm2306.slow
theorem norm2306_valid : norm2306.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2306.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2306 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2306_valid)
def norm2307 : NormCertificate := Strichartz.RadialFast30.norm2307.slow
theorem norm2307_valid : norm2307.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2307.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2307 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2307_valid)
def norm2308 : NormCertificate := Strichartz.RadialFast30.norm2308.slow
theorem norm2308_valid : norm2308.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2308.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2308 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2308_valid)
def norm2309 : NormCertificate := Strichartz.RadialFast30.norm2309.slow
theorem norm2309_valid : norm2309.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2309.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2309 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2309_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
