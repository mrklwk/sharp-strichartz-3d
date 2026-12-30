module

public import Strichartz.RadialFast30Batch128
import all Strichartz.RadialFast30Batch128
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1280 : NormCertificate := Strichartz.RadialFast30.norm1280.slow
theorem norm1280_valid : norm1280.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1280.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1280 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1280_valid)
def norm1281 : NormCertificate := Strichartz.RadialFast30.norm1281.slow
theorem norm1281_valid : norm1281.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1281.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1281 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1281_valid)
def norm1282 : NormCertificate := Strichartz.RadialFast30.norm1282.slow
theorem norm1282_valid : norm1282.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1282.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1282 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1282_valid)
def norm1283 : NormCertificate := Strichartz.RadialFast30.norm1283.slow
theorem norm1283_valid : norm1283.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1283.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1283 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1283_valid)
def norm1284 : NormCertificate := Strichartz.RadialFast30.norm1284.slow
theorem norm1284_valid : norm1284.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1284.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1284 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1284_valid)
def norm1285 : NormCertificate := Strichartz.RadialFast30.norm1285.slow
theorem norm1285_valid : norm1285.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1285.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1285 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1285_valid)
def norm1286 : NormCertificate := Strichartz.RadialFast30.norm1286.slow
theorem norm1286_valid : norm1286.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1286.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1286 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1286_valid)
def norm1287 : NormCertificate := Strichartz.RadialFast30.norm1287.slow
theorem norm1287_valid : norm1287.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1287.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1287 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1287_valid)
def norm1288 : NormCertificate := Strichartz.RadialFast30.norm1288.slow
theorem norm1288_valid : norm1288.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1288.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1288 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1288_valid)
def norm1289 : NormCertificate := Strichartz.RadialFast30.norm1289.slow
theorem norm1289_valid : norm1289.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1289.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1289 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1289_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
