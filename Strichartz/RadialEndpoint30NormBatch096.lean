module

public import Strichartz.RadialFast30Batch096
import all Strichartz.RadialFast30Batch096
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0960 : NormCertificate := Strichartz.RadialFast30.norm0960.slow
theorem norm0960_valid : norm0960.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0960.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0960 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm0960_valid)
def norm0961 : NormCertificate := Strichartz.RadialFast30.norm0961.slow
theorem norm0961_valid : norm0961.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0961.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0961 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm0961_valid)
def norm0962 : NormCertificate := Strichartz.RadialFast30.norm0962.slow
theorem norm0962_valid : norm0962.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0962.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0962 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm0962_valid)
def norm0963 : NormCertificate := Strichartz.RadialFast30.norm0963.slow
theorem norm0963_valid : norm0963.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0963.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0963 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm0963_valid)
def norm0964 : NormCertificate := Strichartz.RadialFast30.norm0964.slow
theorem norm0964_valid : norm0964.Valid arc048 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0964.Valid a) fast_arc048)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0964 Strichartz.RadialFast30.arc048 Strichartz.RadialFast30.norm0964_valid)
def norm0965 : NormCertificate := Strichartz.RadialFast30.norm0965.slow
theorem norm0965_valid : norm0965.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0965.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0965 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm0965_valid)
def norm0966 : NormCertificate := Strichartz.RadialFast30.norm0966.slow
theorem norm0966_valid : norm0966.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0966.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0966 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm0966_valid)
def norm0967 : NormCertificate := Strichartz.RadialFast30.norm0967.slow
theorem norm0967_valid : norm0967.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0967.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0967 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm0967_valid)
def norm0968 : NormCertificate := Strichartz.RadialFast30.norm0968.slow
theorem norm0968_valid : norm0968.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0968.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0968 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm0968_valid)
def norm0969 : NormCertificate := Strichartz.RadialFast30.norm0969.slow
theorem norm0969_valid : norm0969.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0969.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0969 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm0969_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
