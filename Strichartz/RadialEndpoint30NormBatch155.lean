module

public import Strichartz.RadialFast30Batch155
import all Strichartz.RadialFast30Batch155
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1550 : NormCertificate := Strichartz.RadialFast30.norm1550.slow
theorem norm1550_valid : norm1550.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1550.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1550 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1550_valid)
def norm1551 : NormCertificate := Strichartz.RadialFast30.norm1551.slow
theorem norm1551_valid : norm1551.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1551.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1551 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1551_valid)
def norm1552 : NormCertificate := Strichartz.RadialFast30.norm1552.slow
theorem norm1552_valid : norm1552.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1552.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1552 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1552_valid)
def norm1553 : NormCertificate := Strichartz.RadialFast30.norm1553.slow
theorem norm1553_valid : norm1553.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1553.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1553 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1553_valid)
def norm1554 : NormCertificate := Strichartz.RadialFast30.norm1554.slow
theorem norm1554_valid : norm1554.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1554.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1554 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1554_valid)
def norm1555 : NormCertificate := Strichartz.RadialFast30.norm1555.slow
theorem norm1555_valid : norm1555.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1555.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1555 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1555_valid)
def norm1556 : NormCertificate := Strichartz.RadialFast30.norm1556.slow
theorem norm1556_valid : norm1556.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1556.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1556 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1556_valid)
def norm1557 : NormCertificate := Strichartz.RadialFast30.norm1557.slow
theorem norm1557_valid : norm1557.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1557.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1557 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1557_valid)
def norm1558 : NormCertificate := Strichartz.RadialFast30.norm1558.slow
theorem norm1558_valid : norm1558.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1558.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1558 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1558_valid)
def norm1559 : NormCertificate := Strichartz.RadialFast30.norm1559.slow
theorem norm1559_valid : norm1559.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1559.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1559 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1559_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
