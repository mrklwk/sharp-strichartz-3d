module

public import Strichartz.RadialFast30Batch111
import all Strichartz.RadialFast30Batch111
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1110 : NormCertificate := Strichartz.RadialFast30.norm1110.slow
theorem norm1110_valid : norm1110.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1110.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1110 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1110_valid)
def norm1111 : NormCertificate := Strichartz.RadialFast30.norm1111.slow
theorem norm1111_valid : norm1111.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1111.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1111 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1111_valid)
def norm1112 : NormCertificate := Strichartz.RadialFast30.norm1112.slow
theorem norm1112_valid : norm1112.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1112.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1112 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1112_valid)
def norm1113 : NormCertificate := Strichartz.RadialFast30.norm1113.slow
theorem norm1113_valid : norm1113.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1113.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1113 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1113_valid)
def norm1114 : NormCertificate := Strichartz.RadialFast30.norm1114.slow
theorem norm1114_valid : norm1114.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1114.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1114 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1114_valid)
def norm1115 : NormCertificate := Strichartz.RadialFast30.norm1115.slow
theorem norm1115_valid : norm1115.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1115.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1115 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1115_valid)
def norm1116 : NormCertificate := Strichartz.RadialFast30.norm1116.slow
theorem norm1116_valid : norm1116.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1116.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1116 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1116_valid)
def norm1117 : NormCertificate := Strichartz.RadialFast30.norm1117.slow
theorem norm1117_valid : norm1117.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1117.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1117 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1117_valid)
def norm1118 : NormCertificate := Strichartz.RadialFast30.norm1118.slow
theorem norm1118_valid : norm1118.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1118.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1118 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1118_valid)
def norm1119 : NormCertificate := Strichartz.RadialFast30.norm1119.slow
theorem norm1119_valid : norm1119.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1119.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1119 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1119_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
