module

public import Strichartz.RadialFast30Batch075
import all Strichartz.RadialFast30Batch075
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0750 : NormCertificate := Strichartz.RadialFast30.norm0750.slow
theorem norm0750_valid : norm0750.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0750.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0750 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm0750_valid)
def norm0751 : NormCertificate := Strichartz.RadialFast30.norm0751.slow
theorem norm0751_valid : norm0751.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0751.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0751 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm0751_valid)
def norm0752 : NormCertificate := Strichartz.RadialFast30.norm0752.slow
theorem norm0752_valid : norm0752.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0752.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0752 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm0752_valid)
def norm0753 : NormCertificate := Strichartz.RadialFast30.norm0753.slow
theorem norm0753_valid : norm0753.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0753.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0753 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm0753_valid)
def norm0754 : NormCertificate := Strichartz.RadialFast30.norm0754.slow
theorem norm0754_valid : norm0754.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0754.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0754 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm0754_valid)
def norm0755 : NormCertificate := Strichartz.RadialFast30.norm0755.slow
theorem norm0755_valid : norm0755.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0755.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0755 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm0755_valid)
def norm0756 : NormCertificate := Strichartz.RadialFast30.norm0756.slow
theorem norm0756_valid : norm0756.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0756.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0756 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm0756_valid)
def norm0757 : NormCertificate := Strichartz.RadialFast30.norm0757.slow
theorem norm0757_valid : norm0757.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0757.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0757 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm0757_valid)
def norm0758 : NormCertificate := Strichartz.RadialFast30.norm0758.slow
theorem norm0758_valid : norm0758.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0758.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0758 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm0758_valid)
def norm0759 : NormCertificate := Strichartz.RadialFast30.norm0759.slow
theorem norm0759_valid : norm0759.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0759.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0759 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm0759_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
