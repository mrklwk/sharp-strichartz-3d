module

public import Strichartz.RadialFast30Batch149
import all Strichartz.RadialFast30Batch149
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1490 : NormCertificate := Strichartz.RadialFast30.norm1490.slow
theorem norm1490_valid : norm1490.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1490.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1490 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1490_valid)
def norm1491 : NormCertificate := Strichartz.RadialFast30.norm1491.slow
theorem norm1491_valid : norm1491.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1491.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1491 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1491_valid)
def norm1492 : NormCertificate := Strichartz.RadialFast30.norm1492.slow
theorem norm1492_valid : norm1492.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1492.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1492 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1492_valid)
def norm1493 : NormCertificate := Strichartz.RadialFast30.norm1493.slow
theorem norm1493_valid : norm1493.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1493.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1493 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1493_valid)
def norm1494 : NormCertificate := Strichartz.RadialFast30.norm1494.slow
theorem norm1494_valid : norm1494.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1494.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1494 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1494_valid)
def norm1495 : NormCertificate := Strichartz.RadialFast30.norm1495.slow
theorem norm1495_valid : norm1495.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1495.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1495 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1495_valid)
def norm1496 : NormCertificate := Strichartz.RadialFast30.norm1496.slow
theorem norm1496_valid : norm1496.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1496.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1496 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1496_valid)
def norm1497 : NormCertificate := Strichartz.RadialFast30.norm1497.slow
theorem norm1497_valid : norm1497.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1497.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1497 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1497_valid)
def norm1498 : NormCertificate := Strichartz.RadialFast30.norm1498.slow
theorem norm1498_valid : norm1498.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1498.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1498 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1498_valid)
def norm1499 : NormCertificate := Strichartz.RadialFast30.norm1499.slow
theorem norm1499_valid : norm1499.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1499.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1499 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1499_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
