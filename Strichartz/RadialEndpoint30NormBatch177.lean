module

public import Strichartz.RadialFast30Batch177
import all Strichartz.RadialFast30Batch177
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1770 : NormCertificate := Strichartz.RadialFast30.norm1770.slow
theorem norm1770_valid : norm1770.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1770.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1770 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1770_valid)
def norm1771 : NormCertificate := Strichartz.RadialFast30.norm1771.slow
theorem norm1771_valid : norm1771.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1771.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1771 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1771_valid)
def norm1772 : NormCertificate := Strichartz.RadialFast30.norm1772.slow
theorem norm1772_valid : norm1772.Valid arc001 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1772.Valid a) fast_arc001)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1772 Strichartz.RadialFast30.arc001 Strichartz.RadialFast30.norm1772_valid)
def norm1773 : NormCertificate := Strichartz.RadialFast30.norm1773.slow
theorem norm1773_valid : norm1773.Valid arc002 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1773.Valid a) fast_arc002)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1773 Strichartz.RadialFast30.arc002 Strichartz.RadialFast30.norm1773_valid)
def norm1774 : NormCertificate := Strichartz.RadialFast30.norm1774.slow
theorem norm1774_valid : norm1774.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1774.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1774 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1774_valid)
def norm1775 : NormCertificate := Strichartz.RadialFast30.norm1775.slow
theorem norm1775_valid : norm1775.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1775.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1775 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1775_valid)
def norm1776 : NormCertificate := Strichartz.RadialFast30.norm1776.slow
theorem norm1776_valid : norm1776.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1776.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1776 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1776_valid)
def norm1777 : NormCertificate := Strichartz.RadialFast30.norm1777.slow
theorem norm1777_valid : norm1777.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1777.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1777 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1777_valid)
def norm1778 : NormCertificate := Strichartz.RadialFast30.norm1778.slow
theorem norm1778_valid : norm1778.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1778.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1778 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1778_valid)
def norm1779 : NormCertificate := Strichartz.RadialFast30.norm1779.slow
theorem norm1779_valid : norm1779.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1779.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1779 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1779_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
