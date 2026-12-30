module

public import Strichartz.RadialFast30Batch143
import all Strichartz.RadialFast30Batch143
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1430 : NormCertificate := Strichartz.RadialFast30.norm1430.slow
theorem norm1430_valid : norm1430.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1430.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1430 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1430_valid)
def norm1431 : NormCertificate := Strichartz.RadialFast30.norm1431.slow
theorem norm1431_valid : norm1431.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1431.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1431 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1431_valid)
def norm1432 : NormCertificate := Strichartz.RadialFast30.norm1432.slow
theorem norm1432_valid : norm1432.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1432.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1432 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1432_valid)
def norm1433 : NormCertificate := Strichartz.RadialFast30.norm1433.slow
theorem norm1433_valid : norm1433.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1433.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1433 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1433_valid)
def norm1434 : NormCertificate := Strichartz.RadialFast30.norm1434.slow
theorem norm1434_valid : norm1434.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1434.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1434 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1434_valid)
def norm1435 : NormCertificate := Strichartz.RadialFast30.norm1435.slow
theorem norm1435_valid : norm1435.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1435.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1435 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1435_valid)
def norm1436 : NormCertificate := Strichartz.RadialFast30.norm1436.slow
theorem norm1436_valid : norm1436.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1436.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1436 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1436_valid)
def norm1437 : NormCertificate := Strichartz.RadialFast30.norm1437.slow
theorem norm1437_valid : norm1437.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1437.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1437 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1437_valid)
def norm1438 : NormCertificate := Strichartz.RadialFast30.norm1438.slow
theorem norm1438_valid : norm1438.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1438.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1438 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1438_valid)
def norm1439 : NormCertificate := Strichartz.RadialFast30.norm1439.slow
theorem norm1439_valid : norm1439.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1439.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1439 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1439_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
