module

public import Strichartz.RadialFast30Batch242
import all Strichartz.RadialFast30Batch242
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2420 : NormCertificate := Strichartz.RadialFast30.norm2420.slow
theorem norm2420_valid : norm2420.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2420.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2420 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2420_valid)
def norm2421 : NormCertificate := Strichartz.RadialFast30.norm2421.slow
theorem norm2421_valid : norm2421.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2421.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2421 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2421_valid)
def norm2422 : NormCertificate := Strichartz.RadialFast30.norm2422.slow
theorem norm2422_valid : norm2422.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2422.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2422 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2422_valid)
def norm2423 : NormCertificate := Strichartz.RadialFast30.norm2423.slow
theorem norm2423_valid : norm2423.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2423.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2423 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2423_valid)
def norm2424 : NormCertificate := Strichartz.RadialFast30.norm2424.slow
theorem norm2424_valid : norm2424.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2424.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2424 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2424_valid)
def norm2425 : NormCertificate := Strichartz.RadialFast30.norm2425.slow
theorem norm2425_valid : norm2425.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2425.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2425 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2425_valid)
def norm2426 : NormCertificate := Strichartz.RadialFast30.norm2426.slow
theorem norm2426_valid : norm2426.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2426.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2426 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2426_valid)
def norm2427 : NormCertificate := Strichartz.RadialFast30.norm2427.slow
theorem norm2427_valid : norm2427.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2427.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2427 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2427_valid)
def norm2428 : NormCertificate := Strichartz.RadialFast30.norm2428.slow
theorem norm2428_valid : norm2428.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2428.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2428 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm2428_valid)
def norm2429 : NormCertificate := Strichartz.RadialFast30.norm2429.slow
theorem norm2429_valid : norm2429.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2429.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2429 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2429_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
