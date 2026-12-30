module

public import Strichartz.RadialFast30Batch145
import all Strichartz.RadialFast30Batch145
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1450 : NormCertificate := Strichartz.RadialFast30.norm1450.slow
theorem norm1450_valid : norm1450.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1450.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1450 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1450_valid)
def norm1451 : NormCertificate := Strichartz.RadialFast30.norm1451.slow
theorem norm1451_valid : norm1451.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1451.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1451 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1451_valid)
def norm1452 : NormCertificate := Strichartz.RadialFast30.norm1452.slow
theorem norm1452_valid : norm1452.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1452.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1452 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1452_valid)
def norm1453 : NormCertificate := Strichartz.RadialFast30.norm1453.slow
theorem norm1453_valid : norm1453.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1453.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1453 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1453_valid)
def norm1454 : NormCertificate := Strichartz.RadialFast30.norm1454.slow
theorem norm1454_valid : norm1454.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1454.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1454 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1454_valid)
def norm1455 : NormCertificate := Strichartz.RadialFast30.norm1455.slow
theorem norm1455_valid : norm1455.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1455.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1455 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1455_valid)
def norm1456 : NormCertificate := Strichartz.RadialFast30.norm1456.slow
theorem norm1456_valid : norm1456.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1456.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1456 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1456_valid)
def norm1457 : NormCertificate := Strichartz.RadialFast30.norm1457.slow
theorem norm1457_valid : norm1457.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1457.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1457 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1457_valid)
def norm1458 : NormCertificate := Strichartz.RadialFast30.norm1458.slow
theorem norm1458_valid : norm1458.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1458.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1458 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1458_valid)
def norm1459 : NormCertificate := Strichartz.RadialFast30.norm1459.slow
theorem norm1459_valid : norm1459.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1459.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1459 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1459_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
