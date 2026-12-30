module

public import Strichartz.RadialFast30Batch183
import all Strichartz.RadialFast30Batch183
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1830 : NormCertificate := Strichartz.RadialFast30.norm1830.slow
theorem norm1830_valid : norm1830.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1830.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1830 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1830_valid)
def norm1831 : NormCertificate := Strichartz.RadialFast30.norm1831.slow
theorem norm1831_valid : norm1831.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1831.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1831 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1831_valid)
def norm1832 : NormCertificate := Strichartz.RadialFast30.norm1832.slow
theorem norm1832_valid : norm1832.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1832.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1832 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1832_valid)
def norm1833 : NormCertificate := Strichartz.RadialFast30.norm1833.slow
theorem norm1833_valid : norm1833.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1833.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1833 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1833_valid)
def norm1834 : NormCertificate := Strichartz.RadialFast30.norm1834.slow
theorem norm1834_valid : norm1834.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1834.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1834 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1834_valid)
def norm1835 : NormCertificate := Strichartz.RadialFast30.norm1835.slow
theorem norm1835_valid : norm1835.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1835.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1835 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1835_valid)
def norm1836 : NormCertificate := Strichartz.RadialFast30.norm1836.slow
theorem norm1836_valid : norm1836.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1836.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1836 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1836_valid)
def norm1837 : NormCertificate := Strichartz.RadialFast30.norm1837.slow
theorem norm1837_valid : norm1837.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1837.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1837 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1837_valid)
def norm1838 : NormCertificate := Strichartz.RadialFast30.norm1838.slow
theorem norm1838_valid : norm1838.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1838.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1838 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1838_valid)
def norm1839 : NormCertificate := Strichartz.RadialFast30.norm1839.slow
theorem norm1839_valid : norm1839.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1839.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1839 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1839_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
