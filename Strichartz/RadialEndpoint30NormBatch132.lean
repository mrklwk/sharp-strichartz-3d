module

public import Strichartz.RadialFast30Batch132
import all Strichartz.RadialFast30Batch132
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1320 : NormCertificate := Strichartz.RadialFast30.norm1320.slow
theorem norm1320_valid : norm1320.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1320.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1320 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1320_valid)
def norm1321 : NormCertificate := Strichartz.RadialFast30.norm1321.slow
theorem norm1321_valid : norm1321.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1321.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1321 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1321_valid)
def norm1322 : NormCertificate := Strichartz.RadialFast30.norm1322.slow
theorem norm1322_valid : norm1322.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1322.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1322 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1322_valid)
def norm1323 : NormCertificate := Strichartz.RadialFast30.norm1323.slow
theorem norm1323_valid : norm1323.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1323.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1323 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1323_valid)
def norm1324 : NormCertificate := Strichartz.RadialFast30.norm1324.slow
theorem norm1324_valid : norm1324.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1324.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1324 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1324_valid)
def norm1325 : NormCertificate := Strichartz.RadialFast30.norm1325.slow
theorem norm1325_valid : norm1325.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1325.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1325 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1325_valid)
def norm1326 : NormCertificate := Strichartz.RadialFast30.norm1326.slow
theorem norm1326_valid : norm1326.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1326.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1326 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1326_valid)
def norm1327 : NormCertificate := Strichartz.RadialFast30.norm1327.slow
theorem norm1327_valid : norm1327.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1327.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1327 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1327_valid)
def norm1328 : NormCertificate := Strichartz.RadialFast30.norm1328.slow
theorem norm1328_valid : norm1328.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1328.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1328 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1328_valid)
def norm1329 : NormCertificate := Strichartz.RadialFast30.norm1329.slow
theorem norm1329_valid : norm1329.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1329.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1329 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1329_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
