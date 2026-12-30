module

public import Strichartz.RadialFast30Batch115
import all Strichartz.RadialFast30Batch115
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1150 : NormCertificate := Strichartz.RadialFast30.norm1150.slow
theorem norm1150_valid : norm1150.Valid arc065 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1150.Valid a) fast_arc065)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1150 Strichartz.RadialFast30.arc065 Strichartz.RadialFast30.norm1150_valid)
def norm1151 : NormCertificate := Strichartz.RadialFast30.norm1151.slow
theorem norm1151_valid : norm1151.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1151.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1151 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1151_valid)
def norm1152 : NormCertificate := Strichartz.RadialFast30.norm1152.slow
theorem norm1152_valid : norm1152.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1152.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1152 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm1152_valid)
def norm1153 : NormCertificate := Strichartz.RadialFast30.norm1153.slow
theorem norm1153_valid : norm1153.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1153.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1153 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm1153_valid)
def norm1154 : NormCertificate := Strichartz.RadialFast30.norm1154.slow
theorem norm1154_valid : norm1154.Valid arc077 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1154.Valid a) fast_arc077)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1154 Strichartz.RadialFast30.arc077 Strichartz.RadialFast30.norm1154_valid)
def norm1155 : NormCertificate := Strichartz.RadialFast30.norm1155.slow
theorem norm1155_valid : norm1155.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1155.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1155 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1155_valid)
def norm1156 : NormCertificate := Strichartz.RadialFast30.norm1156.slow
theorem norm1156_valid : norm1156.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1156.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1156 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm1156_valid)
def norm1157 : NormCertificate := Strichartz.RadialFast30.norm1157.slow
theorem norm1157_valid : norm1157.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1157.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1157 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1157_valid)
def norm1158 : NormCertificate := Strichartz.RadialFast30.norm1158.slow
theorem norm1158_valid : norm1158.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1158.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1158 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm1158_valid)
def norm1159 : NormCertificate := Strichartz.RadialFast30.norm1159.slow
theorem norm1159_valid : norm1159.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1159.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1159 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1159_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
