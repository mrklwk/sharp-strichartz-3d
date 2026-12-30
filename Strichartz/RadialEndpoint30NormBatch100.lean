module

public import Strichartz.RadialFast30Batch100
import all Strichartz.RadialFast30Batch100
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1000 : NormCertificate := Strichartz.RadialFast30.norm1000.slow
theorem norm1000_valid : norm1000.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1000.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1000 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1000_valid)
def norm1001 : NormCertificate := Strichartz.RadialFast30.norm1001.slow
theorem norm1001_valid : norm1001.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1001.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1001 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1001_valid)
def norm1002 : NormCertificate := Strichartz.RadialFast30.norm1002.slow
theorem norm1002_valid : norm1002.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1002.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1002 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1002_valid)
def norm1003 : NormCertificate := Strichartz.RadialFast30.norm1003.slow
theorem norm1003_valid : norm1003.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1003.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1003 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1003_valid)
def norm1004 : NormCertificate := Strichartz.RadialFast30.norm1004.slow
theorem norm1004_valid : norm1004.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1004.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1004 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1004_valid)
def norm1005 : NormCertificate := Strichartz.RadialFast30.norm1005.slow
theorem norm1005_valid : norm1005.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1005.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1005 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1005_valid)
def norm1006 : NormCertificate := Strichartz.RadialFast30.norm1006.slow
theorem norm1006_valid : norm1006.Valid arc028 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1006.Valid a) fast_arc028)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1006 Strichartz.RadialFast30.arc028 Strichartz.RadialFast30.norm1006_valid)
def norm1007 : NormCertificate := Strichartz.RadialFast30.norm1007.slow
theorem norm1007_valid : norm1007.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1007.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1007 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1007_valid)
def norm1008 : NormCertificate := Strichartz.RadialFast30.norm1008.slow
theorem norm1008_valid : norm1008.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1008.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1008 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1008_valid)
def norm1009 : NormCertificate := Strichartz.RadialFast30.norm1009.slow
theorem norm1009_valid : norm1009.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1009.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1009 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1009_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
