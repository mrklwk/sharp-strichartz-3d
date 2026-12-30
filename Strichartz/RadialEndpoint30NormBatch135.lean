module

public import Strichartz.RadialFast30Batch135
import all Strichartz.RadialFast30Batch135
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1350 : NormCertificate := Strichartz.RadialFast30.norm1350.slow
theorem norm1350_valid : norm1350.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1350.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1350 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1350_valid)
def norm1351 : NormCertificate := Strichartz.RadialFast30.norm1351.slow
theorem norm1351_valid : norm1351.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1351.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1351 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1351_valid)
def norm1352 : NormCertificate := Strichartz.RadialFast30.norm1352.slow
theorem norm1352_valid : norm1352.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1352.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1352 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1352_valid)
def norm1353 : NormCertificate := Strichartz.RadialFast30.norm1353.slow
theorem norm1353_valid : norm1353.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1353.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1353 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1353_valid)
def norm1354 : NormCertificate := Strichartz.RadialFast30.norm1354.slow
theorem norm1354_valid : norm1354.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1354.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1354 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1354_valid)
def norm1355 : NormCertificate := Strichartz.RadialFast30.norm1355.slow
theorem norm1355_valid : norm1355.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1355.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1355 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1355_valid)
def norm1356 : NormCertificate := Strichartz.RadialFast30.norm1356.slow
theorem norm1356_valid : norm1356.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1356.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1356 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1356_valid)
def norm1357 : NormCertificate := Strichartz.RadialFast30.norm1357.slow
theorem norm1357_valid : norm1357.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1357.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1357 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1357_valid)
def norm1358 : NormCertificate := Strichartz.RadialFast30.norm1358.slow
theorem norm1358_valid : norm1358.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1358.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1358 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1358_valid)
def norm1359 : NormCertificate := Strichartz.RadialFast30.norm1359.slow
theorem norm1359_valid : norm1359.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1359.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1359 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1359_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
