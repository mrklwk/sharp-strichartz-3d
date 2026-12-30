module

public import Strichartz.RadialFast30Batch083
import all Strichartz.RadialFast30Batch083
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0830 : NormCertificate := Strichartz.RadialFast30.norm0830.slow
theorem norm0830_valid : norm0830.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0830.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0830 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0830_valid)
def norm0831 : NormCertificate := Strichartz.RadialFast30.norm0831.slow
theorem norm0831_valid : norm0831.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0831.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0831 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0831_valid)
def norm0832 : NormCertificate := Strichartz.RadialFast30.norm0832.slow
theorem norm0832_valid : norm0832.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0832.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0832 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0832_valid)
def norm0833 : NormCertificate := Strichartz.RadialFast30.norm0833.slow
theorem norm0833_valid : norm0833.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0833.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0833 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0833_valid)
def norm0834 : NormCertificate := Strichartz.RadialFast30.norm0834.slow
theorem norm0834_valid : norm0834.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0834.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0834 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0834_valid)
def norm0835 : NormCertificate := Strichartz.RadialFast30.norm0835.slow
theorem norm0835_valid : norm0835.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0835.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0835 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm0835_valid)
def norm0836 : NormCertificate := Strichartz.RadialFast30.norm0836.slow
theorem norm0836_valid : norm0836.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0836.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0836 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0836_valid)
def norm0837 : NormCertificate := Strichartz.RadialFast30.norm0837.slow
theorem norm0837_valid : norm0837.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0837.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0837 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0837_valid)
def norm0838 : NormCertificate := Strichartz.RadialFast30.norm0838.slow
theorem norm0838_valid : norm0838.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0838.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0838 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0838_valid)
def norm0839 : NormCertificate := Strichartz.RadialFast30.norm0839.slow
theorem norm0839_valid : norm0839.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0839.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0839 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0839_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
