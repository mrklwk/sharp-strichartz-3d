module

public import Strichartz.RadialFast30Batch113
import all Strichartz.RadialFast30Batch113
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1130 : NormCertificate := Strichartz.RadialFast30.norm1130.slow
theorem norm1130_valid : norm1130.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1130.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1130 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1130_valid)
def norm1131 : NormCertificate := Strichartz.RadialFast30.norm1131.slow
theorem norm1131_valid : norm1131.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1131.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1131 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1131_valid)
def norm1132 : NormCertificate := Strichartz.RadialFast30.norm1132.slow
theorem norm1132_valid : norm1132.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1132.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1132 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm1132_valid)
def norm1133 : NormCertificate := Strichartz.RadialFast30.norm1133.slow
theorem norm1133_valid : norm1133.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1133.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1133 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1133_valid)
def norm1134 : NormCertificate := Strichartz.RadialFast30.norm1134.slow
theorem norm1134_valid : norm1134.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1134.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1134 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm1134_valid)
def norm1135 : NormCertificate := Strichartz.RadialFast30.norm1135.slow
theorem norm1135_valid : norm1135.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1135.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1135 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1135_valid)
def norm1136 : NormCertificate := Strichartz.RadialFast30.norm1136.slow
theorem norm1136_valid : norm1136.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1136.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1136 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm1136_valid)
def norm1137 : NormCertificate := Strichartz.RadialFast30.norm1137.slow
theorem norm1137_valid : norm1137.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1137.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1137 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1137_valid)
def norm1138 : NormCertificate := Strichartz.RadialFast30.norm1138.slow
theorem norm1138_valid : norm1138.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1138.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1138 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm1138_valid)
def norm1139 : NormCertificate := Strichartz.RadialFast30.norm1139.slow
theorem norm1139_valid : norm1139.Valid arc046 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1139.Valid a) fast_arc046)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1139 Strichartz.RadialFast30.arc046 Strichartz.RadialFast30.norm1139_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
