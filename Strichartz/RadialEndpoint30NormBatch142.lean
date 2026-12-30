module

public import Strichartz.RadialFast30Batch142
import all Strichartz.RadialFast30Batch142
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1420 : NormCertificate := Strichartz.RadialFast30.norm1420.slow
theorem norm1420_valid : norm1420.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1420.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1420 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1420_valid)
def norm1421 : NormCertificate := Strichartz.RadialFast30.norm1421.slow
theorem norm1421_valid : norm1421.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1421.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1421 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1421_valid)
def norm1422 : NormCertificate := Strichartz.RadialFast30.norm1422.slow
theorem norm1422_valid : norm1422.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1422.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1422 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1422_valid)
def norm1423 : NormCertificate := Strichartz.RadialFast30.norm1423.slow
theorem norm1423_valid : norm1423.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1423.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1423 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1423_valid)
def norm1424 : NormCertificate := Strichartz.RadialFast30.norm1424.slow
theorem norm1424_valid : norm1424.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1424.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1424 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1424_valid)
def norm1425 : NormCertificate := Strichartz.RadialFast30.norm1425.slow
theorem norm1425_valid : norm1425.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1425.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1425 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1425_valid)
def norm1426 : NormCertificate := Strichartz.RadialFast30.norm1426.slow
theorem norm1426_valid : norm1426.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1426.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1426 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1426_valid)
def norm1427 : NormCertificate := Strichartz.RadialFast30.norm1427.slow
theorem norm1427_valid : norm1427.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1427.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1427 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1427_valid)
def norm1428 : NormCertificate := Strichartz.RadialFast30.norm1428.slow
theorem norm1428_valid : norm1428.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1428.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1428 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1428_valid)
def norm1429 : NormCertificate := Strichartz.RadialFast30.norm1429.slow
theorem norm1429_valid : norm1429.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1429.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1429 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1429_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
