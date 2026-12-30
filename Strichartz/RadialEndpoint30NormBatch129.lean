module

public import Strichartz.RadialFast30Batch129
import all Strichartz.RadialFast30Batch129
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1290 : NormCertificate := Strichartz.RadialFast30.norm1290.slow
theorem norm1290_valid : norm1290.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1290.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1290 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1290_valid)
def norm1291 : NormCertificate := Strichartz.RadialFast30.norm1291.slow
theorem norm1291_valid : norm1291.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1291.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1291 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1291_valid)
def norm1292 : NormCertificate := Strichartz.RadialFast30.norm1292.slow
theorem norm1292_valid : norm1292.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1292.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1292 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1292_valid)
def norm1293 : NormCertificate := Strichartz.RadialFast30.norm1293.slow
theorem norm1293_valid : norm1293.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1293.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1293 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1293_valid)
def norm1294 : NormCertificate := Strichartz.RadialFast30.norm1294.slow
theorem norm1294_valid : norm1294.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1294.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1294 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1294_valid)
def norm1295 : NormCertificate := Strichartz.RadialFast30.norm1295.slow
theorem norm1295_valid : norm1295.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1295.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1295 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1295_valid)
def norm1296 : NormCertificate := Strichartz.RadialFast30.norm1296.slow
theorem norm1296_valid : norm1296.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1296.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1296 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1296_valid)
def norm1297 : NormCertificate := Strichartz.RadialFast30.norm1297.slow
theorem norm1297_valid : norm1297.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1297.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1297 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1297_valid)
def norm1298 : NormCertificate := Strichartz.RadialFast30.norm1298.slow
theorem norm1298_valid : norm1298.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1298.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1298 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1298_valid)
def norm1299 : NormCertificate := Strichartz.RadialFast30.norm1299.slow
theorem norm1299_valid : norm1299.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1299.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1299 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1299_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
