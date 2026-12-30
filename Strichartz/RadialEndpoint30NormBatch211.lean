module

public import Strichartz.RadialFast30Batch211
import all Strichartz.RadialFast30Batch211
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2110 : NormCertificate := Strichartz.RadialFast30.norm2110.slow
theorem norm2110_valid : norm2110.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2110.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2110 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2110_valid)
def norm2111 : NormCertificate := Strichartz.RadialFast30.norm2111.slow
theorem norm2111_valid : norm2111.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2111.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2111 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2111_valid)
def norm2112 : NormCertificate := Strichartz.RadialFast30.norm2112.slow
theorem norm2112_valid : norm2112.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2112.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2112 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2112_valid)
def norm2113 : NormCertificate := Strichartz.RadialFast30.norm2113.slow
theorem norm2113_valid : norm2113.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2113.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2113 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm2113_valid)
def norm2114 : NormCertificate := Strichartz.RadialFast30.norm2114.slow
theorem norm2114_valid : norm2114.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2114.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2114 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2114_valid)
def norm2115 : NormCertificate := Strichartz.RadialFast30.norm2115.slow
theorem norm2115_valid : norm2115.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2115.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2115 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm2115_valid)
def norm2116 : NormCertificate := Strichartz.RadialFast30.norm2116.slow
theorem norm2116_valid : norm2116.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2116.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2116 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2116_valid)
def norm2117 : NormCertificate := Strichartz.RadialFast30.norm2117.slow
theorem norm2117_valid : norm2117.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2117.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2117 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2117_valid)
def norm2118 : NormCertificate := Strichartz.RadialFast30.norm2118.slow
theorem norm2118_valid : norm2118.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2118.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2118 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2118_valid)
def norm2119 : NormCertificate := Strichartz.RadialFast30.norm2119.slow
theorem norm2119_valid : norm2119.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2119.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2119 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2119_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
