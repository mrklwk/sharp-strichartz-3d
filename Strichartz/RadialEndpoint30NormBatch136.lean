module

public import Strichartz.RadialFast30Batch136
import all Strichartz.RadialFast30Batch136
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1360 : NormCertificate := Strichartz.RadialFast30.norm1360.slow
theorem norm1360_valid : norm1360.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1360.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1360 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1360_valid)
def norm1361 : NormCertificate := Strichartz.RadialFast30.norm1361.slow
theorem norm1361_valid : norm1361.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1361.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1361 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1361_valid)
def norm1362 : NormCertificate := Strichartz.RadialFast30.norm1362.slow
theorem norm1362_valid : norm1362.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1362.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1362 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1362_valid)
def norm1363 : NormCertificate := Strichartz.RadialFast30.norm1363.slow
theorem norm1363_valid : norm1363.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1363.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1363 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1363_valid)
def norm1364 : NormCertificate := Strichartz.RadialFast30.norm1364.slow
theorem norm1364_valid : norm1364.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1364.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1364 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1364_valid)
def norm1365 : NormCertificate := Strichartz.RadialFast30.norm1365.slow
theorem norm1365_valid : norm1365.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1365.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1365 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1365_valid)
def norm1366 : NormCertificate := Strichartz.RadialFast30.norm1366.slow
theorem norm1366_valid : norm1366.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1366.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1366 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1366_valid)
def norm1367 : NormCertificate := Strichartz.RadialFast30.norm1367.slow
theorem norm1367_valid : norm1367.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1367.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1367 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1367_valid)
def norm1368 : NormCertificate := Strichartz.RadialFast30.norm1368.slow
theorem norm1368_valid : norm1368.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1368.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1368 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1368_valid)
def norm1369 : NormCertificate := Strichartz.RadialFast30.norm1369.slow
theorem norm1369_valid : norm1369.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1369.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1369 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1369_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
