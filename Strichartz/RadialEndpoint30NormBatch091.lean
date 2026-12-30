module

public import Strichartz.RadialFast30Batch091
import all Strichartz.RadialFast30Batch091
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0910 : NormCertificate := Strichartz.RadialFast30.norm0910.slow
theorem norm0910_valid : norm0910.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0910.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0910 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm0910_valid)
def norm0911 : NormCertificate := Strichartz.RadialFast30.norm0911.slow
theorem norm0911_valid : norm0911.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0911.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0911 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm0911_valid)
def norm0912 : NormCertificate := Strichartz.RadialFast30.norm0912.slow
theorem norm0912_valid : norm0912.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0912.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0912 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm0912_valid)
def norm0913 : NormCertificate := Strichartz.RadialFast30.norm0913.slow
theorem norm0913_valid : norm0913.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0913.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0913 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm0913_valid)
def norm0914 : NormCertificate := Strichartz.RadialFast30.norm0914.slow
theorem norm0914_valid : norm0914.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0914.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0914 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm0914_valid)
def norm0915 : NormCertificate := Strichartz.RadialFast30.norm0915.slow
theorem norm0915_valid : norm0915.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0915.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0915 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm0915_valid)
def norm0916 : NormCertificate := Strichartz.RadialFast30.norm0916.slow
theorem norm0916_valid : norm0916.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0916.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0916 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm0916_valid)
def norm0917 : NormCertificate := Strichartz.RadialFast30.norm0917.slow
theorem norm0917_valid : norm0917.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0917.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0917 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm0917_valid)
def norm0918 : NormCertificate := Strichartz.RadialFast30.norm0918.slow
theorem norm0918_valid : norm0918.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0918.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0918 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm0918_valid)
def norm0919 : NormCertificate := Strichartz.RadialFast30.norm0919.slow
theorem norm0919_valid : norm0919.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0919.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0919 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm0919_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
