module

public import Strichartz.RadialFast30Batch232
import all Strichartz.RadialFast30Batch232
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2320 : NormCertificate := Strichartz.RadialFast30.norm2320.slow
theorem norm2320_valid : norm2320.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2320.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2320 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2320_valid)
def norm2321 : NormCertificate := Strichartz.RadialFast30.norm2321.slow
theorem norm2321_valid : norm2321.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2321.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2321 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2321_valid)
def norm2322 : NormCertificate := Strichartz.RadialFast30.norm2322.slow
theorem norm2322_valid : norm2322.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2322.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2322 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2322_valid)
def norm2323 : NormCertificate := Strichartz.RadialFast30.norm2323.slow
theorem norm2323_valid : norm2323.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2323.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2323 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2323_valid)
def norm2324 : NormCertificate := Strichartz.RadialFast30.norm2324.slow
theorem norm2324_valid : norm2324.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2324.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2324 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2324_valid)
def norm2325 : NormCertificate := Strichartz.RadialFast30.norm2325.slow
theorem norm2325_valid : norm2325.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2325.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2325 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2325_valid)
def norm2326 : NormCertificate := Strichartz.RadialFast30.norm2326.slow
theorem norm2326_valid : norm2326.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2326.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2326 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2326_valid)
def norm2327 : NormCertificate := Strichartz.RadialFast30.norm2327.slow
theorem norm2327_valid : norm2327.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2327.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2327 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2327_valid)
def norm2328 : NormCertificate := Strichartz.RadialFast30.norm2328.slow
theorem norm2328_valid : norm2328.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2328.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2328 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2328_valid)
def norm2329 : NormCertificate := Strichartz.RadialFast30.norm2329.slow
theorem norm2329_valid : norm2329.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2329.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2329 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2329_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
