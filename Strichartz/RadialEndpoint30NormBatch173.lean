module

public import Strichartz.RadialFast30Batch173
import all Strichartz.RadialFast30Batch173
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1730 : NormCertificate := Strichartz.RadialFast30.norm1730.slow
theorem norm1730_valid : norm1730.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1730.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1730 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1730_valid)
def norm1731 : NormCertificate := Strichartz.RadialFast30.norm1731.slow
theorem norm1731_valid : norm1731.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1731.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1731 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1731_valid)
def norm1732 : NormCertificate := Strichartz.RadialFast30.norm1732.slow
theorem norm1732_valid : norm1732.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1732.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1732 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1732_valid)
def norm1733 : NormCertificate := Strichartz.RadialFast30.norm1733.slow
theorem norm1733_valid : norm1733.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1733.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1733 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1733_valid)
def norm1734 : NormCertificate := Strichartz.RadialFast30.norm1734.slow
theorem norm1734_valid : norm1734.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1734.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1734 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1734_valid)
def norm1735 : NormCertificate := Strichartz.RadialFast30.norm1735.slow
theorem norm1735_valid : norm1735.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1735.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1735 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1735_valid)
def norm1736 : NormCertificate := Strichartz.RadialFast30.norm1736.slow
theorem norm1736_valid : norm1736.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1736.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1736 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1736_valid)
def norm1737 : NormCertificate := Strichartz.RadialFast30.norm1737.slow
theorem norm1737_valid : norm1737.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1737.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1737 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1737_valid)
def norm1738 : NormCertificate := Strichartz.RadialFast30.norm1738.slow
theorem norm1738_valid : norm1738.Valid arc002 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1738.Valid a) fast_arc002)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1738 Strichartz.RadialFast30.arc002 Strichartz.RadialFast30.norm1738_valid)
def norm1739 : NormCertificate := Strichartz.RadialFast30.norm1739.slow
theorem norm1739_valid : norm1739.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1739.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1739 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1739_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
