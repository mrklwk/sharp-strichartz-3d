module

public import Strichartz.RadialFast30Batch137
import all Strichartz.RadialFast30Batch137
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1370 : NormCertificate := Strichartz.RadialFast30.norm1370.slow
theorem norm1370_valid : norm1370.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1370.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1370 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1370_valid)
def norm1371 : NormCertificate := Strichartz.RadialFast30.norm1371.slow
theorem norm1371_valid : norm1371.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1371.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1371 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1371_valid)
def norm1372 : NormCertificate := Strichartz.RadialFast30.norm1372.slow
theorem norm1372_valid : norm1372.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1372.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1372 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1372_valid)
def norm1373 : NormCertificate := Strichartz.RadialFast30.norm1373.slow
theorem norm1373_valid : norm1373.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1373.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1373 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1373_valid)
def norm1374 : NormCertificate := Strichartz.RadialFast30.norm1374.slow
theorem norm1374_valid : norm1374.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1374.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1374 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1374_valid)
def norm1375 : NormCertificate := Strichartz.RadialFast30.norm1375.slow
theorem norm1375_valid : norm1375.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1375.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1375 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1375_valid)
def norm1376 : NormCertificate := Strichartz.RadialFast30.norm1376.slow
theorem norm1376_valid : norm1376.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1376.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1376 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1376_valid)
def norm1377 : NormCertificate := Strichartz.RadialFast30.norm1377.slow
theorem norm1377_valid : norm1377.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1377.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1377 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1377_valid)
def norm1378 : NormCertificate := Strichartz.RadialFast30.norm1378.slow
theorem norm1378_valid : norm1378.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1378.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1378 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1378_valid)
def norm1379 : NormCertificate := Strichartz.RadialFast30.norm1379.slow
theorem norm1379_valid : norm1379.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1379.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1379 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1379_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
