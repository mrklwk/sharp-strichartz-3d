module

public import Strichartz.RadialFast30Batch174
import all Strichartz.RadialFast30Batch174
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1740 : NormCertificate := Strichartz.RadialFast30.norm1740.slow
theorem norm1740_valid : norm1740.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1740.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1740 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1740_valid)
def norm1741 : NormCertificate := Strichartz.RadialFast30.norm1741.slow
theorem norm1741_valid : norm1741.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1741.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1741 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1741_valid)
def norm1742 : NormCertificate := Strichartz.RadialFast30.norm1742.slow
theorem norm1742_valid : norm1742.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1742.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1742 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1742_valid)
def norm1743 : NormCertificate := Strichartz.RadialFast30.norm1743.slow
theorem norm1743_valid : norm1743.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1743.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1743 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1743_valid)
def norm1744 : NormCertificate := Strichartz.RadialFast30.norm1744.slow
theorem norm1744_valid : norm1744.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1744.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1744 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1744_valid)
def norm1745 : NormCertificate := Strichartz.RadialFast30.norm1745.slow
theorem norm1745_valid : norm1745.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1745.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1745 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1745_valid)
def norm1746 : NormCertificate := Strichartz.RadialFast30.norm1746.slow
theorem norm1746_valid : norm1746.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1746.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1746 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1746_valid)
def norm1747 : NormCertificate := Strichartz.RadialFast30.norm1747.slow
theorem norm1747_valid : norm1747.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1747.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1747 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1747_valid)
def norm1748 : NormCertificate := Strichartz.RadialFast30.norm1748.slow
theorem norm1748_valid : norm1748.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1748.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1748 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1748_valid)
def norm1749 : NormCertificate := Strichartz.RadialFast30.norm1749.slow
theorem norm1749_valid : norm1749.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1749.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1749 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1749_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
