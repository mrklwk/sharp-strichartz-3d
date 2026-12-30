module

public import Strichartz.RadialFast30Batch114
import all Strichartz.RadialFast30Batch114
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1140 : NormCertificate := Strichartz.RadialFast30.norm1140.slow
theorem norm1140_valid : norm1140.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1140.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1140 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1140_valid)
def norm1141 : NormCertificate := Strichartz.RadialFast30.norm1141.slow
theorem norm1141_valid : norm1141.Valid arc048 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1141.Valid a) fast_arc048)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1141 Strichartz.RadialFast30.arc048 Strichartz.RadialFast30.norm1141_valid)
def norm1142 : NormCertificate := Strichartz.RadialFast30.norm1142.slow
theorem norm1142_valid : norm1142.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1142.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1142 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1142_valid)
def norm1143 : NormCertificate := Strichartz.RadialFast30.norm1143.slow
theorem norm1143_valid : norm1143.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1143.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1143 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm1143_valid)
def norm1144 : NormCertificate := Strichartz.RadialFast30.norm1144.slow
theorem norm1144_valid : norm1144.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1144.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1144 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1144_valid)
def norm1145 : NormCertificate := Strichartz.RadialFast30.norm1145.slow
theorem norm1145_valid : norm1145.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1145.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1145 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm1145_valid)
def norm1146 : NormCertificate := Strichartz.RadialFast30.norm1146.slow
theorem norm1146_valid : norm1146.Valid arc057 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1146.Valid a) fast_arc057)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1146 Strichartz.RadialFast30.arc057 Strichartz.RadialFast30.norm1146_valid)
def norm1147 : NormCertificate := Strichartz.RadialFast30.norm1147.slow
theorem norm1147_valid : norm1147.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1147.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1147 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1147_valid)
def norm1148 : NormCertificate := Strichartz.RadialFast30.norm1148.slow
theorem norm1148_valid : norm1148.Valid arc061 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1148.Valid a) fast_arc061)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1148 Strichartz.RadialFast30.arc061 Strichartz.RadialFast30.norm1148_valid)
def norm1149 : NormCertificate := Strichartz.RadialFast30.norm1149.slow
theorem norm1149_valid : norm1149.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1149.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1149 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm1149_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
