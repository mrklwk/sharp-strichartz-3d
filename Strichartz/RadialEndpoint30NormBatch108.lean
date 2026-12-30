module

public import Strichartz.RadialFast30Batch108
import all Strichartz.RadialFast30Batch108
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1080 : NormCertificate := Strichartz.RadialFast30.norm1080.slow
theorem norm1080_valid : norm1080.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1080.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1080 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1080_valid)
def norm1081 : NormCertificate := Strichartz.RadialFast30.norm1081.slow
theorem norm1081_valid : norm1081.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1081.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1081 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm1081_valid)
def norm1082 : NormCertificate := Strichartz.RadialFast30.norm1082.slow
theorem norm1082_valid : norm1082.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1082.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1082 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1082_valid)
def norm1083 : NormCertificate := Strichartz.RadialFast30.norm1083.slow
theorem norm1083_valid : norm1083.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1083.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1083 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm1083_valid)
def norm1084 : NormCertificate := Strichartz.RadialFast30.norm1084.slow
theorem norm1084_valid : norm1084.Valid arc065 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1084.Valid a) fast_arc065)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1084 Strichartz.RadialFast30.arc065 Strichartz.RadialFast30.norm1084_valid)
def norm1085 : NormCertificate := Strichartz.RadialFast30.norm1085.slow
theorem norm1085_valid : norm1085.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1085.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1085 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1085_valid)
def norm1086 : NormCertificate := Strichartz.RadialFast30.norm1086.slow
theorem norm1086_valid : norm1086.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1086.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1086 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm1086_valid)
def norm1087 : NormCertificate := Strichartz.RadialFast30.norm1087.slow
theorem norm1087_valid : norm1087.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1087.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1087 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm1087_valid)
def norm1088 : NormCertificate := Strichartz.RadialFast30.norm1088.slow
theorem norm1088_valid : norm1088.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1088.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1088 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1088_valid)
def norm1089 : NormCertificate := Strichartz.RadialFast30.norm1089.slow
theorem norm1089_valid : norm1089.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1089.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1089 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm1089_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
