module

public import Strichartz.RadialFast30Batch110
import all Strichartz.RadialFast30Batch110
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1100 : NormCertificate := Strichartz.RadialFast30.norm1100.slow
theorem norm1100_valid : norm1100.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1100.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1100 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm1100_valid)
def norm1101 : NormCertificate := Strichartz.RadialFast30.norm1101.slow
theorem norm1101_valid : norm1101.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1101.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1101 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm1101_valid)
def norm1102 : NormCertificate := Strichartz.RadialFast30.norm1102.slow
theorem norm1102_valid : norm1102.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1102.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1102 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1102_valid)
def norm1103 : NormCertificate := Strichartz.RadialFast30.norm1103.slow
theorem norm1103_valid : norm1103.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1103.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1103 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1103_valid)
def norm1104 : NormCertificate := Strichartz.RadialFast30.norm1104.slow
theorem norm1104_valid : norm1104.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1104.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1104 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm1104_valid)
def norm1105 : NormCertificate := Strichartz.RadialFast30.norm1105.slow
theorem norm1105_valid : norm1105.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1105.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1105 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1105_valid)
def norm1106 : NormCertificate := Strichartz.RadialFast30.norm1106.slow
theorem norm1106_valid : norm1106.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1106.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1106 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1106_valid)
def norm1107 : NormCertificate := Strichartz.RadialFast30.norm1107.slow
theorem norm1107_valid : norm1107.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1107.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1107 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1107_valid)
def norm1108 : NormCertificate := Strichartz.RadialFast30.norm1108.slow
theorem norm1108_valid : norm1108.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1108.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1108 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1108_valid)
def norm1109 : NormCertificate := Strichartz.RadialFast30.norm1109.slow
theorem norm1109_valid : norm1109.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1109.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1109 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1109_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
