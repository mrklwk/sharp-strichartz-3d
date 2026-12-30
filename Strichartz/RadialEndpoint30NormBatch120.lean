module

public import Strichartz.RadialFast30Batch120
import all Strichartz.RadialFast30Batch120
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1200 : NormCertificate := Strichartz.RadialFast30.norm1200.slow
theorem norm1200_valid : norm1200.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1200.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1200 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1200_valid)
def norm1201 : NormCertificate := Strichartz.RadialFast30.norm1201.slow
theorem norm1201_valid : norm1201.Valid arc034 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1201.Valid a) fast_arc034)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1201 Strichartz.RadialFast30.arc034 Strichartz.RadialFast30.norm1201_valid)
def norm1202 : NormCertificate := Strichartz.RadialFast30.norm1202.slow
theorem norm1202_valid : norm1202.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1202.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1202 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1202_valid)
def norm1203 : NormCertificate := Strichartz.RadialFast30.norm1203.slow
theorem norm1203_valid : norm1203.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1203.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1203 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm1203_valid)
def norm1204 : NormCertificate := Strichartz.RadialFast30.norm1204.slow
theorem norm1204_valid : norm1204.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1204.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1204 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1204_valid)
def norm1205 : NormCertificate := Strichartz.RadialFast30.norm1205.slow
theorem norm1205_valid : norm1205.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1205.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1205 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm1205_valid)
def norm1206 : NormCertificate := Strichartz.RadialFast30.norm1206.slow
theorem norm1206_valid : norm1206.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1206.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1206 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1206_valid)
def norm1207 : NormCertificate := Strichartz.RadialFast30.norm1207.slow
theorem norm1207_valid : norm1207.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1207.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1207 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm1207_valid)
def norm1208 : NormCertificate := Strichartz.RadialFast30.norm1208.slow
theorem norm1208_valid : norm1208.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1208.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1208 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1208_valid)
def norm1209 : NormCertificate := Strichartz.RadialFast30.norm1209.slow
theorem norm1209_valid : norm1209.Valid arc044 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1209.Valid a) fast_arc044)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1209 Strichartz.RadialFast30.arc044 Strichartz.RadialFast30.norm1209_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
