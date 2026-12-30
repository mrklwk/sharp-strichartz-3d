module

public import Strichartz.RadialFast30Batch133
import all Strichartz.RadialFast30Batch133
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1330 : NormCertificate := Strichartz.RadialFast30.norm1330.slow
theorem norm1330_valid : norm1330.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1330.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1330 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1330_valid)
def norm1331 : NormCertificate := Strichartz.RadialFast30.norm1331.slow
theorem norm1331_valid : norm1331.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1331.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1331 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1331_valid)
def norm1332 : NormCertificate := Strichartz.RadialFast30.norm1332.slow
theorem norm1332_valid : norm1332.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1332.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1332 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1332_valid)
def norm1333 : NormCertificate := Strichartz.RadialFast30.norm1333.slow
theorem norm1333_valid : norm1333.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1333.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1333 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1333_valid)
def norm1334 : NormCertificate := Strichartz.RadialFast30.norm1334.slow
theorem norm1334_valid : norm1334.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1334.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1334 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1334_valid)
def norm1335 : NormCertificate := Strichartz.RadialFast30.norm1335.slow
theorem norm1335_valid : norm1335.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1335.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1335 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1335_valid)
def norm1336 : NormCertificate := Strichartz.RadialFast30.norm1336.slow
theorem norm1336_valid : norm1336.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1336.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1336 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1336_valid)
def norm1337 : NormCertificate := Strichartz.RadialFast30.norm1337.slow
theorem norm1337_valid : norm1337.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1337.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1337 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1337_valid)
def norm1338 : NormCertificate := Strichartz.RadialFast30.norm1338.slow
theorem norm1338_valid : norm1338.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1338.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1338 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1338_valid)
def norm1339 : NormCertificate := Strichartz.RadialFast30.norm1339.slow
theorem norm1339_valid : norm1339.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1339.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1339 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1339_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
