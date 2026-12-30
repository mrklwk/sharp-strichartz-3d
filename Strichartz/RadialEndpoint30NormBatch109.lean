module

public import Strichartz.RadialFast30Batch109
import all Strichartz.RadialFast30Batch109
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1090 : NormCertificate := Strichartz.RadialFast30.norm1090.slow
theorem norm1090_valid : norm1090.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1090.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1090 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1090_valid)
def norm1091 : NormCertificate := Strichartz.RadialFast30.norm1091.slow
theorem norm1091_valid : norm1091.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1091.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1091 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm1091_valid)
def norm1092 : NormCertificate := Strichartz.RadialFast30.norm1092.slow
theorem norm1092_valid : norm1092.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1092.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1092 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1092_valid)
def norm1093 : NormCertificate := Strichartz.RadialFast30.norm1093.slow
theorem norm1093_valid : norm1093.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1093.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1093 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm1093_valid)
def norm1094 : NormCertificate := Strichartz.RadialFast30.norm1094.slow
theorem norm1094_valid : norm1094.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1094.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1094 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1094_valid)
def norm1095 : NormCertificate := Strichartz.RadialFast30.norm1095.slow
theorem norm1095_valid : norm1095.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1095.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1095 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1095_valid)
def norm1096 : NormCertificate := Strichartz.RadialFast30.norm1096.slow
theorem norm1096_valid : norm1096.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1096.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1096 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1096_valid)
def norm1097 : NormCertificate := Strichartz.RadialFast30.norm1097.slow
theorem norm1097_valid : norm1097.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1097.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1097 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1097_valid)
def norm1098 : NormCertificate := Strichartz.RadialFast30.norm1098.slow
theorem norm1098_valid : norm1098.Valid arc094 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1098.Valid a) fast_arc094)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1098 Strichartz.RadialFast30.arc094 Strichartz.RadialFast30.norm1098_valid)
def norm1099 : NormCertificate := Strichartz.RadialFast30.norm1099.slow
theorem norm1099_valid : norm1099.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1099.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1099 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1099_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
