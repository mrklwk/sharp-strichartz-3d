module

public import Strichartz.RadialFast30Batch103
import all Strichartz.RadialFast30Batch103
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1030 : NormCertificate := Strichartz.RadialFast30.norm1030.slow
theorem norm1030_valid : norm1030.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1030.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1030 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm1030_valid)
def norm1031 : NormCertificate := Strichartz.RadialFast30.norm1031.slow
theorem norm1031_valid : norm1031.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1031.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1031 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1031_valid)
def norm1032 : NormCertificate := Strichartz.RadialFast30.norm1032.slow
theorem norm1032_valid : norm1032.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1032.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1032 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm1032_valid)
def norm1033 : NormCertificate := Strichartz.RadialFast30.norm1033.slow
theorem norm1033_valid : norm1033.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1033.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1033 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1033_valid)
def norm1034 : NormCertificate := Strichartz.RadialFast30.norm1034.slow
theorem norm1034_valid : norm1034.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1034.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1034 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm1034_valid)
def norm1035 : NormCertificate := Strichartz.RadialFast30.norm1035.slow
theorem norm1035_valid : norm1035.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1035.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1035 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1035_valid)
def norm1036 : NormCertificate := Strichartz.RadialFast30.norm1036.slow
theorem norm1036_valid : norm1036.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1036.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1036 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm1036_valid)
def norm1037 : NormCertificate := Strichartz.RadialFast30.norm1037.slow
theorem norm1037_valid : norm1037.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1037.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1037 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1037_valid)
def norm1038 : NormCertificate := Strichartz.RadialFast30.norm1038.slow
theorem norm1038_valid : norm1038.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1038.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1038 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm1038_valid)
def norm1039 : NormCertificate := Strichartz.RadialFast30.norm1039.slow
theorem norm1039_valid : norm1039.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1039.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1039 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1039_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
