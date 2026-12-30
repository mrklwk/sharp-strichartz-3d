module

public import Strichartz.RadialFast30Batch158
import all Strichartz.RadialFast30Batch158
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1580 : NormCertificate := Strichartz.RadialFast30.norm1580.slow
theorem norm1580_valid : norm1580.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1580.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1580 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1580_valid)
def norm1581 : NormCertificate := Strichartz.RadialFast30.norm1581.slow
theorem norm1581_valid : norm1581.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1581.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1581 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1581_valid)
def norm1582 : NormCertificate := Strichartz.RadialFast30.norm1582.slow
theorem norm1582_valid : norm1582.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1582.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1582 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1582_valid)
def norm1583 : NormCertificate := Strichartz.RadialFast30.norm1583.slow
theorem norm1583_valid : norm1583.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1583.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1583 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1583_valid)
def norm1584 : NormCertificate := Strichartz.RadialFast30.norm1584.slow
theorem norm1584_valid : norm1584.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1584.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1584 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1584_valid)
def norm1585 : NormCertificate := Strichartz.RadialFast30.norm1585.slow
theorem norm1585_valid : norm1585.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1585.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1585 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1585_valid)
def norm1586 : NormCertificate := Strichartz.RadialFast30.norm1586.slow
theorem norm1586_valid : norm1586.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1586.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1586 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1586_valid)
def norm1587 : NormCertificate := Strichartz.RadialFast30.norm1587.slow
theorem norm1587_valid : norm1587.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1587.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1587 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1587_valid)
def norm1588 : NormCertificate := Strichartz.RadialFast30.norm1588.slow
theorem norm1588_valid : norm1588.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1588.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1588 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1588_valid)
def norm1589 : NormCertificate := Strichartz.RadialFast30.norm1589.slow
theorem norm1589_valid : norm1589.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1589.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1589 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1589_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
