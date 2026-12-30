module

public import Strichartz.RadialFast30Batch105
import all Strichartz.RadialFast30Batch105
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1050 : NormCertificate := Strichartz.RadialFast30.norm1050.slow
theorem norm1050_valid : norm1050.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1050.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1050 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1050_valid)
def norm1051 : NormCertificate := Strichartz.RadialFast30.norm1051.slow
theorem norm1051_valid : norm1051.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1051.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1051 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1051_valid)
def norm1052 : NormCertificate := Strichartz.RadialFast30.norm1052.slow
theorem norm1052_valid : norm1052.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1052.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1052 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1052_valid)
def norm1053 : NormCertificate := Strichartz.RadialFast30.norm1053.slow
theorem norm1053_valid : norm1053.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1053.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1053 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1053_valid)
def norm1054 : NormCertificate := Strichartz.RadialFast30.norm1054.slow
theorem norm1054_valid : norm1054.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1054.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1054 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1054_valid)
def norm1055 : NormCertificate := Strichartz.RadialFast30.norm1055.slow
theorem norm1055_valid : norm1055.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1055.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1055 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1055_valid)
def norm1056 : NormCertificate := Strichartz.RadialFast30.norm1056.slow
theorem norm1056_valid : norm1056.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1056.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1056 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1056_valid)
def norm1057 : NormCertificate := Strichartz.RadialFast30.norm1057.slow
theorem norm1057_valid : norm1057.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1057.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1057 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1057_valid)
def norm1058 : NormCertificate := Strichartz.RadialFast30.norm1058.slow
theorem norm1058_valid : norm1058.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1058.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1058 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1058_valid)
def norm1059 : NormCertificate := Strichartz.RadialFast30.norm1059.slow
theorem norm1059_valid : norm1059.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1059.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1059 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1059_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
