module

public import Strichartz.RadialFast30Batch185
import all Strichartz.RadialFast30Batch185
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1850 : NormCertificate := Strichartz.RadialFast30.norm1850.slow
theorem norm1850_valid : norm1850.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1850.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1850 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1850_valid)
def norm1851 : NormCertificate := Strichartz.RadialFast30.norm1851.slow
theorem norm1851_valid : norm1851.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1851.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1851 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1851_valid)
def norm1852 : NormCertificate := Strichartz.RadialFast30.norm1852.slow
theorem norm1852_valid : norm1852.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1852.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1852 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1852_valid)
def norm1853 : NormCertificate := Strichartz.RadialFast30.norm1853.slow
theorem norm1853_valid : norm1853.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1853.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1853 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1853_valid)
def norm1854 : NormCertificate := Strichartz.RadialFast30.norm1854.slow
theorem norm1854_valid : norm1854.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1854.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1854 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1854_valid)
def norm1855 : NormCertificate := Strichartz.RadialFast30.norm1855.slow
theorem norm1855_valid : norm1855.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1855.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1855 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1855_valid)
def norm1856 : NormCertificate := Strichartz.RadialFast30.norm1856.slow
theorem norm1856_valid : norm1856.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1856.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1856 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1856_valid)
def norm1857 : NormCertificate := Strichartz.RadialFast30.norm1857.slow
theorem norm1857_valid : norm1857.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1857.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1857 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1857_valid)
def norm1858 : NormCertificate := Strichartz.RadialFast30.norm1858.slow
theorem norm1858_valid : norm1858.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1858.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1858 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1858_valid)
def norm1859 : NormCertificate := Strichartz.RadialFast30.norm1859.slow
theorem norm1859_valid : norm1859.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1859.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1859 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1859_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
