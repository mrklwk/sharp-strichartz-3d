module

public import Strichartz.RadialFast30Batch076
import all Strichartz.RadialFast30Batch076
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0760 : NormCertificate := Strichartz.RadialFast30.norm0760.slow
theorem norm0760_valid : norm0760.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0760.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0760 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm0760_valid)
def norm0761 : NormCertificate := Strichartz.RadialFast30.norm0761.slow
theorem norm0761_valid : norm0761.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0761.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0761 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm0761_valid)
def norm0762 : NormCertificate := Strichartz.RadialFast30.norm0762.slow
theorem norm0762_valid : norm0762.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0762.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0762 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm0762_valid)
def norm0763 : NormCertificate := Strichartz.RadialFast30.norm0763.slow
theorem norm0763_valid : norm0763.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0763.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0763 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm0763_valid)
def norm0764 : NormCertificate := Strichartz.RadialFast30.norm0764.slow
theorem norm0764_valid : norm0764.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0764.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0764 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm0764_valid)
def norm0765 : NormCertificate := Strichartz.RadialFast30.norm0765.slow
theorem norm0765_valid : norm0765.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0765.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0765 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm0765_valid)
def norm0766 : NormCertificate := Strichartz.RadialFast30.norm0766.slow
theorem norm0766_valid : norm0766.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0766.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0766 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm0766_valid)
def norm0767 : NormCertificate := Strichartz.RadialFast30.norm0767.slow
theorem norm0767_valid : norm0767.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0767.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0767 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm0767_valid)
def norm0768 : NormCertificate := Strichartz.RadialFast30.norm0768.slow
theorem norm0768_valid : norm0768.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0768.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0768 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm0768_valid)
def norm0769 : NormCertificate := Strichartz.RadialFast30.norm0769.slow
theorem norm0769_valid : norm0769.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0769.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0769 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm0769_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
