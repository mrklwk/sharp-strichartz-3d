module

public import Strichartz.RadialFast30Batch146
import all Strichartz.RadialFast30Batch146
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1460 : NormCertificate := Strichartz.RadialFast30.norm1460.slow
theorem norm1460_valid : norm1460.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1460.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1460 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1460_valid)
def norm1461 : NormCertificate := Strichartz.RadialFast30.norm1461.slow
theorem norm1461_valid : norm1461.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1461.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1461 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1461_valid)
def norm1462 : NormCertificate := Strichartz.RadialFast30.norm1462.slow
theorem norm1462_valid : norm1462.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1462.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1462 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1462_valid)
def norm1463 : NormCertificate := Strichartz.RadialFast30.norm1463.slow
theorem norm1463_valid : norm1463.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1463.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1463 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1463_valid)
def norm1464 : NormCertificate := Strichartz.RadialFast30.norm1464.slow
theorem norm1464_valid : norm1464.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1464.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1464 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1464_valid)
def norm1465 : NormCertificate := Strichartz.RadialFast30.norm1465.slow
theorem norm1465_valid : norm1465.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1465.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1465 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1465_valid)
def norm1466 : NormCertificate := Strichartz.RadialFast30.norm1466.slow
theorem norm1466_valid : norm1466.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1466.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1466 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1466_valid)
def norm1467 : NormCertificate := Strichartz.RadialFast30.norm1467.slow
theorem norm1467_valid : norm1467.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1467.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1467 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1467_valid)
def norm1468 : NormCertificate := Strichartz.RadialFast30.norm1468.slow
theorem norm1468_valid : norm1468.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1468.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1468 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1468_valid)
def norm1469 : NormCertificate := Strichartz.RadialFast30.norm1469.slow
theorem norm1469_valid : norm1469.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1469.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1469 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1469_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
