module

public import Strichartz.RadialFast30Batch187
import all Strichartz.RadialFast30Batch187
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1870 : NormCertificate := Strichartz.RadialFast30.norm1870.slow
theorem norm1870_valid : norm1870.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1870.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1870 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1870_valid)
def norm1871 : NormCertificate := Strichartz.RadialFast30.norm1871.slow
theorem norm1871_valid : norm1871.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1871.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1871 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1871_valid)
def norm1872 : NormCertificate := Strichartz.RadialFast30.norm1872.slow
theorem norm1872_valid : norm1872.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1872.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1872 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1872_valid)
def norm1873 : NormCertificate := Strichartz.RadialFast30.norm1873.slow
theorem norm1873_valid : norm1873.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1873.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1873 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1873_valid)
def norm1874 : NormCertificate := Strichartz.RadialFast30.norm1874.slow
theorem norm1874_valid : norm1874.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1874.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1874 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1874_valid)
def norm1875 : NormCertificate := Strichartz.RadialFast30.norm1875.slow
theorem norm1875_valid : norm1875.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1875.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1875 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1875_valid)
def norm1876 : NormCertificate := Strichartz.RadialFast30.norm1876.slow
theorem norm1876_valid : norm1876.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1876.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1876 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1876_valid)
def norm1877 : NormCertificate := Strichartz.RadialFast30.norm1877.slow
theorem norm1877_valid : norm1877.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1877.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1877 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1877_valid)
def norm1878 : NormCertificate := Strichartz.RadialFast30.norm1878.slow
theorem norm1878_valid : norm1878.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1878.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1878 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1878_valid)
def norm1879 : NormCertificate := Strichartz.RadialFast30.norm1879.slow
theorem norm1879_valid : norm1879.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1879.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1879 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1879_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
