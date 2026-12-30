module

public import Strichartz.RadialFast30Batch224
import all Strichartz.RadialFast30Batch224
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2240 : NormCertificate := Strichartz.RadialFast30.norm2240.slow
theorem norm2240_valid : norm2240.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2240.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2240 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2240_valid)
def norm2241 : NormCertificate := Strichartz.RadialFast30.norm2241.slow
theorem norm2241_valid : norm2241.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2241.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2241 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2241_valid)
def norm2242 : NormCertificate := Strichartz.RadialFast30.norm2242.slow
theorem norm2242_valid : norm2242.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2242.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2242 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2242_valid)
def norm2243 : NormCertificate := Strichartz.RadialFast30.norm2243.slow
theorem norm2243_valid : norm2243.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2243.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2243 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2243_valid)
def norm2244 : NormCertificate := Strichartz.RadialFast30.norm2244.slow
theorem norm2244_valid : norm2244.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2244.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2244 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2244_valid)
def norm2245 : NormCertificate := Strichartz.RadialFast30.norm2245.slow
theorem norm2245_valid : norm2245.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2245.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2245 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2245_valid)
def norm2246 : NormCertificate := Strichartz.RadialFast30.norm2246.slow
theorem norm2246_valid : norm2246.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2246.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2246 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2246_valid)
def norm2247 : NormCertificate := Strichartz.RadialFast30.norm2247.slow
theorem norm2247_valid : norm2247.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2247.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2247 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2247_valid)
def norm2248 : NormCertificate := Strichartz.RadialFast30.norm2248.slow
theorem norm2248_valid : norm2248.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2248.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2248 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2248_valid)
def norm2249 : NormCertificate := Strichartz.RadialFast30.norm2249.slow
theorem norm2249_valid : norm2249.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2249.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2249 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2249_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
