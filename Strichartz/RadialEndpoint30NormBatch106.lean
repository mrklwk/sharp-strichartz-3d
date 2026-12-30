module

public import Strichartz.RadialFast30Batch106
import all Strichartz.RadialFast30Batch106
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1060 : NormCertificate := Strichartz.RadialFast30.norm1060.slow
theorem norm1060_valid : norm1060.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1060.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1060 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1060_valid)
def norm1061 : NormCertificate := Strichartz.RadialFast30.norm1061.slow
theorem norm1061_valid : norm1061.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1061.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1061 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1061_valid)
def norm1062 : NormCertificate := Strichartz.RadialFast30.norm1062.slow
theorem norm1062_valid : norm1062.Valid arc028 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1062.Valid a) fast_arc028)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1062 Strichartz.RadialFast30.arc028 Strichartz.RadialFast30.norm1062_valid)
def norm1063 : NormCertificate := Strichartz.RadialFast30.norm1063.slow
theorem norm1063_valid : norm1063.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1063.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1063 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1063_valid)
def norm1064 : NormCertificate := Strichartz.RadialFast30.norm1064.slow
theorem norm1064_valid : norm1064.Valid arc030 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1064.Valid a) fast_arc030)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1064 Strichartz.RadialFast30.arc030 Strichartz.RadialFast30.norm1064_valid)
def norm1065 : NormCertificate := Strichartz.RadialFast30.norm1065.slow
theorem norm1065_valid : norm1065.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1065.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1065 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1065_valid)
def norm1066 : NormCertificate := Strichartz.RadialFast30.norm1066.slow
theorem norm1066_valid : norm1066.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1066.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1066 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1066_valid)
def norm1067 : NormCertificate := Strichartz.RadialFast30.norm1067.slow
theorem norm1067_valid : norm1067.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1067.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1067 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1067_valid)
def norm1068 : NormCertificate := Strichartz.RadialFast30.norm1068.slow
theorem norm1068_valid : norm1068.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1068.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1068 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm1068_valid)
def norm1069 : NormCertificate := Strichartz.RadialFast30.norm1069.slow
theorem norm1069_valid : norm1069.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1069.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1069 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1069_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
