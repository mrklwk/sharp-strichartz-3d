module

public import Strichartz.RadialFast30Batch226
import all Strichartz.RadialFast30Batch226
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2260 : NormCertificate := Strichartz.RadialFast30.norm2260.slow
theorem norm2260_valid : norm2260.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2260.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2260 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2260_valid)
def norm2261 : NormCertificate := Strichartz.RadialFast30.norm2261.slow
theorem norm2261_valid : norm2261.Valid arc011 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2261.Valid a) fast_arc011)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2261 Strichartz.RadialFast30.arc011 Strichartz.RadialFast30.norm2261_valid)
def norm2262 : NormCertificate := Strichartz.RadialFast30.norm2262.slow
theorem norm2262_valid : norm2262.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2262.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2262 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2262_valid)
def norm2263 : NormCertificate := Strichartz.RadialFast30.norm2263.slow
theorem norm2263_valid : norm2263.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2263.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2263 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2263_valid)
def norm2264 : NormCertificate := Strichartz.RadialFast30.norm2264.slow
theorem norm2264_valid : norm2264.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2264.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2264 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2264_valid)
def norm2265 : NormCertificate := Strichartz.RadialFast30.norm2265.slow
theorem norm2265_valid : norm2265.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2265.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2265 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2265_valid)
def norm2266 : NormCertificate := Strichartz.RadialFast30.norm2266.slow
theorem norm2266_valid : norm2266.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2266.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2266 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2266_valid)
def norm2267 : NormCertificate := Strichartz.RadialFast30.norm2267.slow
theorem norm2267_valid : norm2267.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2267.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2267 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2267_valid)
def norm2268 : NormCertificate := Strichartz.RadialFast30.norm2268.slow
theorem norm2268_valid : norm2268.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2268.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2268 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2268_valid)
def norm2269 : NormCertificate := Strichartz.RadialFast30.norm2269.slow
theorem norm2269_valid : norm2269.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2269.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2269 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2269_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
