module

public import Strichartz.RadialFast30Batch121
import all Strichartz.RadialFast30Batch121
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1210 : NormCertificate := Strichartz.RadialFast30.norm1210.slow
theorem norm1210_valid : norm1210.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1210.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1210 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm1210_valid)
def norm1211 : NormCertificate := Strichartz.RadialFast30.norm1211.slow
theorem norm1211_valid : norm1211.Valid arc046 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1211.Valid a) fast_arc046)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1211 Strichartz.RadialFast30.arc046 Strichartz.RadialFast30.norm1211_valid)
def norm1212 : NormCertificate := Strichartz.RadialFast30.norm1212.slow
theorem norm1212_valid : norm1212.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1212.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1212 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1212_valid)
def norm1213 : NormCertificate := Strichartz.RadialFast30.norm1213.slow
theorem norm1213_valid : norm1213.Valid arc048 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1213.Valid a) fast_arc048)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1213 Strichartz.RadialFast30.arc048 Strichartz.RadialFast30.norm1213_valid)
def norm1214 : NormCertificate := Strichartz.RadialFast30.norm1214.slow
theorem norm1214_valid : norm1214.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1214.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1214 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1214_valid)
def norm1215 : NormCertificate := Strichartz.RadialFast30.norm1215.slow
theorem norm1215_valid : norm1215.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1215.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1215 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm1215_valid)
def norm1216 : NormCertificate := Strichartz.RadialFast30.norm1216.slow
theorem norm1216_valid : norm1216.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1216.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1216 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1216_valid)
def norm1217 : NormCertificate := Strichartz.RadialFast30.norm1217.slow
theorem norm1217_valid : norm1217.Valid arc054 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1217.Valid a) fast_arc054)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1217 Strichartz.RadialFast30.arc054 Strichartz.RadialFast30.norm1217_valid)
def norm1218 : NormCertificate := Strichartz.RadialFast30.norm1218.slow
theorem norm1218_valid : norm1218.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1218.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1218 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm1218_valid)
def norm1219 : NormCertificate := Strichartz.RadialFast30.norm1219.slow
theorem norm1219_valid : norm1219.Valid arc057 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1219.Valid a) fast_arc057)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1219 Strichartz.RadialFast30.arc057 Strichartz.RadialFast30.norm1219_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
