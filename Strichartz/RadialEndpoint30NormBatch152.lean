module

public import Strichartz.RadialFast30Batch152
import all Strichartz.RadialFast30Batch152
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1520 : NormCertificate := Strichartz.RadialFast30.norm1520.slow
theorem norm1520_valid : norm1520.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1520.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1520 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1520_valid)
def norm1521 : NormCertificate := Strichartz.RadialFast30.norm1521.slow
theorem norm1521_valid : norm1521.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1521.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1521 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1521_valid)
def norm1522 : NormCertificate := Strichartz.RadialFast30.norm1522.slow
theorem norm1522_valid : norm1522.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1522.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1522 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1522_valid)
def norm1523 : NormCertificate := Strichartz.RadialFast30.norm1523.slow
theorem norm1523_valid : norm1523.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1523.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1523 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1523_valid)
def norm1524 : NormCertificate := Strichartz.RadialFast30.norm1524.slow
theorem norm1524_valid : norm1524.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1524.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1524 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1524_valid)
def norm1525 : NormCertificate := Strichartz.RadialFast30.norm1525.slow
theorem norm1525_valid : norm1525.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1525.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1525 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1525_valid)
def norm1526 : NormCertificate := Strichartz.RadialFast30.norm1526.slow
theorem norm1526_valid : norm1526.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1526.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1526 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1526_valid)
def norm1527 : NormCertificate := Strichartz.RadialFast30.norm1527.slow
theorem norm1527_valid : norm1527.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1527.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1527 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1527_valid)
def norm1528 : NormCertificate := Strichartz.RadialFast30.norm1528.slow
theorem norm1528_valid : norm1528.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1528.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1528 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1528_valid)
def norm1529 : NormCertificate := Strichartz.RadialFast30.norm1529.slow
theorem norm1529_valid : norm1529.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1529.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1529 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1529_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
