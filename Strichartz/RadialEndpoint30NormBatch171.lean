module

public import Strichartz.RadialFast30Batch171
import all Strichartz.RadialFast30Batch171
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1710 : NormCertificate := Strichartz.RadialFast30.norm1710.slow
theorem norm1710_valid : norm1710.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1710.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1710 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1710_valid)
def norm1711 : NormCertificate := Strichartz.RadialFast30.norm1711.slow
theorem norm1711_valid : norm1711.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1711.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1711 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1711_valid)
def norm1712 : NormCertificate := Strichartz.RadialFast30.norm1712.slow
theorem norm1712_valid : norm1712.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1712.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1712 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1712_valid)
def norm1713 : NormCertificate := Strichartz.RadialFast30.norm1713.slow
theorem norm1713_valid : norm1713.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1713.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1713 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1713_valid)
def norm1714 : NormCertificate := Strichartz.RadialFast30.norm1714.slow
theorem norm1714_valid : norm1714.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1714.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1714 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1714_valid)
def norm1715 : NormCertificate := Strichartz.RadialFast30.norm1715.slow
theorem norm1715_valid : norm1715.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1715.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1715 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1715_valid)
def norm1716 : NormCertificate := Strichartz.RadialFast30.norm1716.slow
theorem norm1716_valid : norm1716.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1716.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1716 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1716_valid)
def norm1717 : NormCertificate := Strichartz.RadialFast30.norm1717.slow
theorem norm1717_valid : norm1717.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1717.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1717 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1717_valid)
def norm1718 : NormCertificate := Strichartz.RadialFast30.norm1718.slow
theorem norm1718_valid : norm1718.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1718.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1718 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1718_valid)
def norm1719 : NormCertificate := Strichartz.RadialFast30.norm1719.slow
theorem norm1719_valid : norm1719.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1719.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1719 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1719_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
