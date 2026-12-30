module

public import Strichartz.RadialFast30Batch123
import all Strichartz.RadialFast30Batch123
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1230 : NormCertificate := Strichartz.RadialFast30.norm1230.slow
theorem norm1230_valid : norm1230.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1230.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1230 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1230_valid)
def norm1231 : NormCertificate := Strichartz.RadialFast30.norm1231.slow
theorem norm1231_valid : norm1231.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1231.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1231 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm1231_valid)
def norm1232 : NormCertificate := Strichartz.RadialFast30.norm1232.slow
theorem norm1232_valid : norm1232.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1232.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1232 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1232_valid)
def norm1233 : NormCertificate := Strichartz.RadialFast30.norm1233.slow
theorem norm1233_valid : norm1233.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1233.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1233 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm1233_valid)
def norm1234 : NormCertificate := Strichartz.RadialFast30.norm1234.slow
theorem norm1234_valid : norm1234.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1234.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1234 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1234_valid)
def norm1235 : NormCertificate := Strichartz.RadialFast30.norm1235.slow
theorem norm1235_valid : norm1235.Valid arc088 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1235.Valid a) fast_arc088)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1235 Strichartz.RadialFast30.arc088 Strichartz.RadialFast30.norm1235_valid)
def norm1236 : NormCertificate := Strichartz.RadialFast30.norm1236.slow
theorem norm1236_valid : norm1236.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1236.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1236 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1236_valid)
def norm1237 : NormCertificate := Strichartz.RadialFast30.norm1237.slow
theorem norm1237_valid : norm1237.Valid arc090 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1237.Valid a) fast_arc090)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1237 Strichartz.RadialFast30.arc090 Strichartz.RadialFast30.norm1237_valid)
def norm1238 : NormCertificate := Strichartz.RadialFast30.norm1238.slow
theorem norm1238_valid : norm1238.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1238.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1238 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1238_valid)
def norm1239 : NormCertificate := Strichartz.RadialFast30.norm1239.slow
theorem norm1239_valid : norm1239.Valid arc092 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1239.Valid a) fast_arc092)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1239 Strichartz.RadialFast30.arc092 Strichartz.RadialFast30.norm1239_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
