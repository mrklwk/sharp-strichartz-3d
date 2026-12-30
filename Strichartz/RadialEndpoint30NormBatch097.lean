module

public import Strichartz.RadialFast30Batch097
import all Strichartz.RadialFast30Batch097
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0970 : NormCertificate := Strichartz.RadialFast30.norm0970.slow
theorem norm0970_valid : norm0970.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0970.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0970 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm0970_valid)
def norm0971 : NormCertificate := Strichartz.RadialFast30.norm0971.slow
theorem norm0971_valid : norm0971.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0971.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0971 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm0971_valid)
def norm0972 : NormCertificate := Strichartz.RadialFast30.norm0972.slow
theorem norm0972_valid : norm0972.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0972.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0972 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm0972_valid)
def norm0973 : NormCertificate := Strichartz.RadialFast30.norm0973.slow
theorem norm0973_valid : norm0973.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0973.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0973 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm0973_valid)
def norm0974 : NormCertificate := Strichartz.RadialFast30.norm0974.slow
theorem norm0974_valid : norm0974.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0974.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0974 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm0974_valid)
def norm0975 : NormCertificate := Strichartz.RadialFast30.norm0975.slow
theorem norm0975_valid : norm0975.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0975.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0975 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm0975_valid)
def norm0976 : NormCertificate := Strichartz.RadialFast30.norm0976.slow
theorem norm0976_valid : norm0976.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0976.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0976 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm0976_valid)
def norm0977 : NormCertificate := Strichartz.RadialFast30.norm0977.slow
theorem norm0977_valid : norm0977.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0977.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0977 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm0977_valid)
def norm0978 : NormCertificate := Strichartz.RadialFast30.norm0978.slow
theorem norm0978_valid : norm0978.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0978.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0978 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm0978_valid)
def norm0979 : NormCertificate := Strichartz.RadialFast30.norm0979.slow
theorem norm0979_valid : norm0979.Valid arc086 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0979.Valid a) fast_arc086)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0979 Strichartz.RadialFast30.arc086 Strichartz.RadialFast30.norm0979_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
