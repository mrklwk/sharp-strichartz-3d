module

public import Strichartz.RadialFast30Batch104
import all Strichartz.RadialFast30Batch104
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1040 : NormCertificate := Strichartz.RadialFast30.norm1040.slow
theorem norm1040_valid : norm1040.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1040.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1040 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1040_valid)
def norm1041 : NormCertificate := Strichartz.RadialFast30.norm1041.slow
theorem norm1041_valid : norm1041.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1041.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1041 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1041_valid)
def norm1042 : NormCertificate := Strichartz.RadialFast30.norm1042.slow
theorem norm1042_valid : norm1042.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1042.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1042 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1042_valid)
def norm1043 : NormCertificate := Strichartz.RadialFast30.norm1043.slow
theorem norm1043_valid : norm1043.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1043.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1043 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1043_valid)
def norm1044 : NormCertificate := Strichartz.RadialFast30.norm1044.slow
theorem norm1044_valid : norm1044.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1044.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1044 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1044_valid)
def norm1045 : NormCertificate := Strichartz.RadialFast30.norm1045.slow
theorem norm1045_valid : norm1045.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1045.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1045 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1045_valid)
def norm1046 : NormCertificate := Strichartz.RadialFast30.norm1046.slow
theorem norm1046_valid : norm1046.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1046.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1046 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1046_valid)
def norm1047 : NormCertificate := Strichartz.RadialFast30.norm1047.slow
theorem norm1047_valid : norm1047.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1047.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1047 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1047_valid)
def norm1048 : NormCertificate := Strichartz.RadialFast30.norm1048.slow
theorem norm1048_valid : norm1048.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1048.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1048 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1048_valid)
def norm1049 : NormCertificate := Strichartz.RadialFast30.norm1049.slow
theorem norm1049_valid : norm1049.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1049.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1049 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1049_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
