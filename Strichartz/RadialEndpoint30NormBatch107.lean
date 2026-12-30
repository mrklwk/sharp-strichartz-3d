module

public import Strichartz.RadialFast30Batch107
import all Strichartz.RadialFast30Batch107
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1070 : NormCertificate := Strichartz.RadialFast30.norm1070.slow
theorem norm1070_valid : norm1070.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1070.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1070 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm1070_valid)
def norm1071 : NormCertificate := Strichartz.RadialFast30.norm1071.slow
theorem norm1071_valid : norm1071.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1071.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1071 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1071_valid)
def norm1072 : NormCertificate := Strichartz.RadialFast30.norm1072.slow
theorem norm1072_valid : norm1072.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1072.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1072 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm1072_valid)
def norm1073 : NormCertificate := Strichartz.RadialFast30.norm1073.slow
theorem norm1073_valid : norm1073.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1073.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1073 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1073_valid)
def norm1074 : NormCertificate := Strichartz.RadialFast30.norm1074.slow
theorem norm1074_valid : norm1074.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1074.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1074 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm1074_valid)
def norm1075 : NormCertificate := Strichartz.RadialFast30.norm1075.slow
theorem norm1075_valid : norm1075.Valid arc046 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1075.Valid a) fast_arc046)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1075 Strichartz.RadialFast30.arc046 Strichartz.RadialFast30.norm1075_valid)
def norm1076 : NormCertificate := Strichartz.RadialFast30.norm1076.slow
theorem norm1076_valid : norm1076.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1076.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1076 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1076_valid)
def norm1077 : NormCertificate := Strichartz.RadialFast30.norm1077.slow
theorem norm1077_valid : norm1077.Valid arc048 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1077.Valid a) fast_arc048)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1077 Strichartz.RadialFast30.arc048 Strichartz.RadialFast30.norm1077_valid)
def norm1078 : NormCertificate := Strichartz.RadialFast30.norm1078.slow
theorem norm1078_valid : norm1078.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1078.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1078 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1078_valid)
def norm1079 : NormCertificate := Strichartz.RadialFast30.norm1079.slow
theorem norm1079_valid : norm1079.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1079.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1079 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm1079_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
