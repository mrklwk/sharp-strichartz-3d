module

public import Strichartz.RadialFast30Batch124
import all Strichartz.RadialFast30Batch124
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1240 : NormCertificate := Strichartz.RadialFast30.norm1240.slow
theorem norm1240_valid : norm1240.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1240.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1240 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1240_valid)
def norm1241 : NormCertificate := Strichartz.RadialFast30.norm1241.slow
theorem norm1241_valid : norm1241.Valid arc094 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1241.Valid a) fast_arc094)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1241 Strichartz.RadialFast30.arc094 Strichartz.RadialFast30.norm1241_valid)
def norm1242 : NormCertificate := Strichartz.RadialFast30.norm1242.slow
theorem norm1242_valid : norm1242.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1242.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1242 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1242_valid)
def norm1243 : NormCertificate := Strichartz.RadialFast30.norm1243.slow
theorem norm1243_valid : norm1243.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1243.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1243 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm1243_valid)
def norm1244 : NormCertificate := Strichartz.RadialFast30.norm1244.slow
theorem norm1244_valid : norm1244.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1244.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1244 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1244_valid)
def norm1245 : NormCertificate := Strichartz.RadialFast30.norm1245.slow
theorem norm1245_valid : norm1245.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1245.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1245 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1245_valid)
def norm1246 : NormCertificate := Strichartz.RadialFast30.norm1246.slow
theorem norm1246_valid : norm1246.Valid arc101 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1246.Valid a) fast_arc101)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1246 Strichartz.RadialFast30.arc101 Strichartz.RadialFast30.norm1246_valid)
def norm1247 : NormCertificate := Strichartz.RadialFast30.norm1247.slow
theorem norm1247_valid : norm1247.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1247.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1247 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1247_valid)
def norm1248 : NormCertificate := Strichartz.RadialFast30.norm1248.slow
theorem norm1248_valid : norm1248.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1248.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1248 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1248_valid)
def norm1249 : NormCertificate := Strichartz.RadialFast30.norm1249.slow
theorem norm1249_valid : norm1249.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1249.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1249 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1249_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
