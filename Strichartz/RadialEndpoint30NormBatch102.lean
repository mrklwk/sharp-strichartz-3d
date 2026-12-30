module

public import Strichartz.RadialFast30Batch102
import all Strichartz.RadialFast30Batch102
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1020 : NormCertificate := Strichartz.RadialFast30.norm1020.slow
theorem norm1020_valid : norm1020.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1020.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1020 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1020_valid)
def norm1021 : NormCertificate := Strichartz.RadialFast30.norm1021.slow
theorem norm1021_valid : norm1021.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1021.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1021 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm1021_valid)
def norm1022 : NormCertificate := Strichartz.RadialFast30.norm1022.slow
theorem norm1022_valid : norm1022.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1022.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1022 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1022_valid)
def norm1023 : NormCertificate := Strichartz.RadialFast30.norm1023.slow
theorem norm1023_valid : norm1023.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1023.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1023 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm1023_valid)
def norm1024 : NormCertificate := Strichartz.RadialFast30.norm1024.slow
theorem norm1024_valid : norm1024.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1024.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1024 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1024_valid)
def norm1025 : NormCertificate := Strichartz.RadialFast30.norm1025.slow
theorem norm1025_valid : norm1025.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1025.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1025 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm1025_valid)
def norm1026 : NormCertificate := Strichartz.RadialFast30.norm1026.slow
theorem norm1026_valid : norm1026.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1026.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1026 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1026_valid)
def norm1027 : NormCertificate := Strichartz.RadialFast30.norm1027.slow
theorem norm1027_valid : norm1027.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1027.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1027 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm1027_valid)
def norm1028 : NormCertificate := Strichartz.RadialFast30.norm1028.slow
theorem norm1028_valid : norm1028.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1028.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1028 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm1028_valid)
def norm1029 : NormCertificate := Strichartz.RadialFast30.norm1029.slow
theorem norm1029_valid : norm1029.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1029.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1029 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1029_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
