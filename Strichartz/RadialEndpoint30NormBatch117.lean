module

public import Strichartz.RadialFast30Batch117
import all Strichartz.RadialFast30Batch117
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1170 : NormCertificate := Strichartz.RadialFast30.norm1170.slow
theorem norm1170_valid : norm1170.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1170.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1170 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1170_valid)
def norm1171 : NormCertificate := Strichartz.RadialFast30.norm1171.slow
theorem norm1171_valid : norm1171.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1171.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1171 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1171_valid)
def norm1172 : NormCertificate := Strichartz.RadialFast30.norm1172.slow
theorem norm1172_valid : norm1172.Valid arc101 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1172.Valid a) fast_arc101)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1172 Strichartz.RadialFast30.arc101 Strichartz.RadialFast30.norm1172_valid)
def norm1173 : NormCertificate := Strichartz.RadialFast30.norm1173.slow
theorem norm1173_valid : norm1173.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1173.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1173 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1173_valid)
def norm1174 : NormCertificate := Strichartz.RadialFast30.norm1174.slow
theorem norm1174_valid : norm1174.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1174.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1174 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1174_valid)
def norm1175 : NormCertificate := Strichartz.RadialFast30.norm1175.slow
theorem norm1175_valid : norm1175.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1175.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1175 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1175_valid)
def norm1176 : NormCertificate := Strichartz.RadialFast30.norm1176.slow
theorem norm1176_valid : norm1176.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1176.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1176 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1176_valid)
def norm1177 : NormCertificate := Strichartz.RadialFast30.norm1177.slow
theorem norm1177_valid : norm1177.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1177.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1177 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1177_valid)
def norm1178 : NormCertificate := Strichartz.RadialFast30.norm1178.slow
theorem norm1178_valid : norm1178.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1178.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1178 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1178_valid)
def norm1179 : NormCertificate := Strichartz.RadialFast30.norm1179.slow
theorem norm1179_valid : norm1179.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1179.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1179 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1179_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
