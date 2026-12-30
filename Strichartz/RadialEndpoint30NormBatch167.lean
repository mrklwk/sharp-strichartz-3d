module

public import Strichartz.RadialFast30Batch167
import all Strichartz.RadialFast30Batch167
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1670 : NormCertificate := Strichartz.RadialFast30.norm1670.slow
theorem norm1670_valid : norm1670.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1670.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1670 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1670_valid)
def norm1671 : NormCertificate := Strichartz.RadialFast30.norm1671.slow
theorem norm1671_valid : norm1671.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1671.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1671 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1671_valid)
def norm1672 : NormCertificate := Strichartz.RadialFast30.norm1672.slow
theorem norm1672_valid : norm1672.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1672.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1672 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1672_valid)
def norm1673 : NormCertificate := Strichartz.RadialFast30.norm1673.slow
theorem norm1673_valid : norm1673.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1673.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1673 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1673_valid)
def norm1674 : NormCertificate := Strichartz.RadialFast30.norm1674.slow
theorem norm1674_valid : norm1674.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1674.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1674 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1674_valid)
def norm1675 : NormCertificate := Strichartz.RadialFast30.norm1675.slow
theorem norm1675_valid : norm1675.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1675.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1675 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1675_valid)
def norm1676 : NormCertificate := Strichartz.RadialFast30.norm1676.slow
theorem norm1676_valid : norm1676.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1676.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1676 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1676_valid)
def norm1677 : NormCertificate := Strichartz.RadialFast30.norm1677.slow
theorem norm1677_valid : norm1677.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1677.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1677 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1677_valid)
def norm1678 : NormCertificate := Strichartz.RadialFast30.norm1678.slow
theorem norm1678_valid : norm1678.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1678.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1678 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1678_valid)
def norm1679 : NormCertificate := Strichartz.RadialFast30.norm1679.slow
theorem norm1679_valid : norm1679.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1679.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1679 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1679_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
