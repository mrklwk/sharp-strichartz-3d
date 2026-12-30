module

public import Strichartz.RadialFast30Batch186
import all Strichartz.RadialFast30Batch186
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1860 : NormCertificate := Strichartz.RadialFast30.norm1860.slow
theorem norm1860_valid : norm1860.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1860.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1860 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1860_valid)
def norm1861 : NormCertificate := Strichartz.RadialFast30.norm1861.slow
theorem norm1861_valid : norm1861.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1861.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1861 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1861_valid)
def norm1862 : NormCertificate := Strichartz.RadialFast30.norm1862.slow
theorem norm1862_valid : norm1862.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1862.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1862 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1862_valid)
def norm1863 : NormCertificate := Strichartz.RadialFast30.norm1863.slow
theorem norm1863_valid : norm1863.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1863.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1863 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1863_valid)
def norm1864 : NormCertificate := Strichartz.RadialFast30.norm1864.slow
theorem norm1864_valid : norm1864.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1864.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1864 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1864_valid)
def norm1865 : NormCertificate := Strichartz.RadialFast30.norm1865.slow
theorem norm1865_valid : norm1865.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1865.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1865 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1865_valid)
def norm1866 : NormCertificate := Strichartz.RadialFast30.norm1866.slow
theorem norm1866_valid : norm1866.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1866.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1866 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1866_valid)
def norm1867 : NormCertificate := Strichartz.RadialFast30.norm1867.slow
theorem norm1867_valid : norm1867.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1867.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1867 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1867_valid)
def norm1868 : NormCertificate := Strichartz.RadialFast30.norm1868.slow
theorem norm1868_valid : norm1868.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1868.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1868 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1868_valid)
def norm1869 : NormCertificate := Strichartz.RadialFast30.norm1869.slow
theorem norm1869_valid : norm1869.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1869.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1869 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1869_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
