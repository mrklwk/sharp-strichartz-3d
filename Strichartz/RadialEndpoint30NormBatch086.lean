module

public import Strichartz.RadialFast30Batch086
import all Strichartz.RadialFast30Batch086
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0860 : NormCertificate := Strichartz.RadialFast30.norm0860.slow
theorem norm0860_valid : norm0860.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0860.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0860 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm0860_valid)
def norm0861 : NormCertificate := Strichartz.RadialFast30.norm0861.slow
theorem norm0861_valid : norm0861.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0861.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0861 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm0861_valid)
def norm0862 : NormCertificate := Strichartz.RadialFast30.norm0862.slow
theorem norm0862_valid : norm0862.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0862.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0862 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm0862_valid)
def norm0863 : NormCertificate := Strichartz.RadialFast30.norm0863.slow
theorem norm0863_valid : norm0863.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0863.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0863 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm0863_valid)
def norm0864 : NormCertificate := Strichartz.RadialFast30.norm0864.slow
theorem norm0864_valid : norm0864.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0864.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0864 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm0864_valid)
def norm0865 : NormCertificate := Strichartz.RadialFast30.norm0865.slow
theorem norm0865_valid : norm0865.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0865.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0865 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm0865_valid)
def norm0866 : NormCertificate := Strichartz.RadialFast30.norm0866.slow
theorem norm0866_valid : norm0866.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0866.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0866 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm0866_valid)
def norm0867 : NormCertificate := Strichartz.RadialFast30.norm0867.slow
theorem norm0867_valid : norm0867.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0867.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0867 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm0867_valid)
def norm0868 : NormCertificate := Strichartz.RadialFast30.norm0868.slow
theorem norm0868_valid : norm0868.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0868.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0868 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm0868_valid)
def norm0869 : NormCertificate := Strichartz.RadialFast30.norm0869.slow
theorem norm0869_valid : norm0869.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0869.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0869 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm0869_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
