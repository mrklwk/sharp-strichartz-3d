module

public import Strichartz.RadialFast30Batch122
import all Strichartz.RadialFast30Batch122
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1220 : NormCertificate := Strichartz.RadialFast30.norm1220.slow
theorem norm1220_valid : norm1220.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1220.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1220 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1220_valid)
def norm1221 : NormCertificate := Strichartz.RadialFast30.norm1221.slow
theorem norm1221_valid : norm1221.Valid arc061 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1221.Valid a) fast_arc061)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1221 Strichartz.RadialFast30.arc061 Strichartz.RadialFast30.norm1221_valid)
def norm1222 : NormCertificate := Strichartz.RadialFast30.norm1222.slow
theorem norm1222_valid : norm1222.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1222.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1222 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm1222_valid)
def norm1223 : NormCertificate := Strichartz.RadialFast30.norm1223.slow
theorem norm1223_valid : norm1223.Valid arc065 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1223.Valid a) fast_arc065)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1223 Strichartz.RadialFast30.arc065 Strichartz.RadialFast30.norm1223_valid)
def norm1224 : NormCertificate := Strichartz.RadialFast30.norm1224.slow
theorem norm1224_valid : norm1224.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1224.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1224 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1224_valid)
def norm1225 : NormCertificate := Strichartz.RadialFast30.norm1225.slow
theorem norm1225_valid : norm1225.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1225.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1225 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm1225_valid)
def norm1226 : NormCertificate := Strichartz.RadialFast30.norm1226.slow
theorem norm1226_valid : norm1226.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1226.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1226 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm1226_valid)
def norm1227 : NormCertificate := Strichartz.RadialFast30.norm1227.slow
theorem norm1227_valid : norm1227.Valid arc077 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1227.Valid a) fast_arc077)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1227 Strichartz.RadialFast30.arc077 Strichartz.RadialFast30.norm1227_valid)
def norm1228 : NormCertificate := Strichartz.RadialFast30.norm1228.slow
theorem norm1228_valid : norm1228.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1228.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1228 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1228_valid)
def norm1229 : NormCertificate := Strichartz.RadialFast30.norm1229.slow
theorem norm1229_valid : norm1229.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1229.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1229 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm1229_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
