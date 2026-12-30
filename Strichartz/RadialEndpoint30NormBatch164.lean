module

public import Strichartz.RadialFast30Batch164
import all Strichartz.RadialFast30Batch164
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1640 : NormCertificate := Strichartz.RadialFast30.norm1640.slow
theorem norm1640_valid : norm1640.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1640.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1640 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1640_valid)
def norm1641 : NormCertificate := Strichartz.RadialFast30.norm1641.slow
theorem norm1641_valid : norm1641.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1641.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1641 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1641_valid)
def norm1642 : NormCertificate := Strichartz.RadialFast30.norm1642.slow
theorem norm1642_valid : norm1642.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1642.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1642 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1642_valid)
def norm1643 : NormCertificate := Strichartz.RadialFast30.norm1643.slow
theorem norm1643_valid : norm1643.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1643.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1643 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1643_valid)
def norm1644 : NormCertificate := Strichartz.RadialFast30.norm1644.slow
theorem norm1644_valid : norm1644.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1644.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1644 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1644_valid)
def norm1645 : NormCertificate := Strichartz.RadialFast30.norm1645.slow
theorem norm1645_valid : norm1645.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1645.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1645 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1645_valid)
def norm1646 : NormCertificate := Strichartz.RadialFast30.norm1646.slow
theorem norm1646_valid : norm1646.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1646.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1646 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1646_valid)
def norm1647 : NormCertificate := Strichartz.RadialFast30.norm1647.slow
theorem norm1647_valid : norm1647.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1647.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1647 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1647_valid)
def norm1648 : NormCertificate := Strichartz.RadialFast30.norm1648.slow
theorem norm1648_valid : norm1648.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1648.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1648 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1648_valid)
def norm1649 : NormCertificate := Strichartz.RadialFast30.norm1649.slow
theorem norm1649_valid : norm1649.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1649.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1649 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1649_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
