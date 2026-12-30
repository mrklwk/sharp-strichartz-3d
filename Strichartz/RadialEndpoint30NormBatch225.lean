module

public import Strichartz.RadialFast30Batch225
import all Strichartz.RadialFast30Batch225
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2250 : NormCertificate := Strichartz.RadialFast30.norm2250.slow
theorem norm2250_valid : norm2250.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2250.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2250 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2250_valid)
def norm2251 : NormCertificate := Strichartz.RadialFast30.norm2251.slow
theorem norm2251_valid : norm2251.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2251.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2251 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2251_valid)
def norm2252 : NormCertificate := Strichartz.RadialFast30.norm2252.slow
theorem norm2252_valid : norm2252.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2252.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2252 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2252_valid)
def norm2253 : NormCertificate := Strichartz.RadialFast30.norm2253.slow
theorem norm2253_valid : norm2253.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2253.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2253 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2253_valid)
def norm2254 : NormCertificate := Strichartz.RadialFast30.norm2254.slow
theorem norm2254_valid : norm2254.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2254.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2254 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2254_valid)
def norm2255 : NormCertificate := Strichartz.RadialFast30.norm2255.slow
theorem norm2255_valid : norm2255.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2255.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2255 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2255_valid)
def norm2256 : NormCertificate := Strichartz.RadialFast30.norm2256.slow
theorem norm2256_valid : norm2256.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2256.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2256 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2256_valid)
def norm2257 : NormCertificate := Strichartz.RadialFast30.norm2257.slow
theorem norm2257_valid : norm2257.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2257.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2257 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2257_valid)
def norm2258 : NormCertificate := Strichartz.RadialFast30.norm2258.slow
theorem norm2258_valid : norm2258.Valid arc008 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2258.Valid a) fast_arc008)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2258 Strichartz.RadialFast30.arc008 Strichartz.RadialFast30.norm2258_valid)
def norm2259 : NormCertificate := Strichartz.RadialFast30.norm2259.slow
theorem norm2259_valid : norm2259.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2259.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2259 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2259_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
