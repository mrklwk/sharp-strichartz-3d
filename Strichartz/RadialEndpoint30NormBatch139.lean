module

public import Strichartz.RadialFast30Batch139
import all Strichartz.RadialFast30Batch139
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1390 : NormCertificate := Strichartz.RadialFast30.norm1390.slow
theorem norm1390_valid : norm1390.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1390.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1390 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1390_valid)
def norm1391 : NormCertificate := Strichartz.RadialFast30.norm1391.slow
theorem norm1391_valid : norm1391.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1391.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1391 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1391_valid)
def norm1392 : NormCertificate := Strichartz.RadialFast30.norm1392.slow
theorem norm1392_valid : norm1392.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1392.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1392 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1392_valid)
def norm1393 : NormCertificate := Strichartz.RadialFast30.norm1393.slow
theorem norm1393_valid : norm1393.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1393.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1393 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1393_valid)
def norm1394 : NormCertificate := Strichartz.RadialFast30.norm1394.slow
theorem norm1394_valid : norm1394.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1394.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1394 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1394_valid)
def norm1395 : NormCertificate := Strichartz.RadialFast30.norm1395.slow
theorem norm1395_valid : norm1395.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1395.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1395 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1395_valid)
def norm1396 : NormCertificate := Strichartz.RadialFast30.norm1396.slow
theorem norm1396_valid : norm1396.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1396.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1396 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1396_valid)
def norm1397 : NormCertificate := Strichartz.RadialFast30.norm1397.slow
theorem norm1397_valid : norm1397.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1397.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1397 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1397_valid)
def norm1398 : NormCertificate := Strichartz.RadialFast30.norm1398.slow
theorem norm1398_valid : norm1398.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1398.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1398 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1398_valid)
def norm1399 : NormCertificate := Strichartz.RadialFast30.norm1399.slow
theorem norm1399_valid : norm1399.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1399.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1399 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1399_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
