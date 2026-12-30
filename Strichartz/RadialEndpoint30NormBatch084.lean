module

public import Strichartz.RadialFast30Batch084
import all Strichartz.RadialFast30Batch084
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0840 : NormCertificate := Strichartz.RadialFast30.norm0840.slow
theorem norm0840_valid : norm0840.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0840.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0840 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0840_valid)
def norm0841 : NormCertificate := Strichartz.RadialFast30.norm0841.slow
theorem norm0841_valid : norm0841.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0841.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0841 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm0841_valid)
def norm0842 : NormCertificate := Strichartz.RadialFast30.norm0842.slow
theorem norm0842_valid : norm0842.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0842.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0842 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm0842_valid)
def norm0843 : NormCertificate := Strichartz.RadialFast30.norm0843.slow
theorem norm0843_valid : norm0843.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0843.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0843 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm0843_valid)
def norm0844 : NormCertificate := Strichartz.RadialFast30.norm0844.slow
theorem norm0844_valid : norm0844.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0844.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0844 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm0844_valid)
def norm0845 : NormCertificate := Strichartz.RadialFast30.norm0845.slow
theorem norm0845_valid : norm0845.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0845.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0845 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm0845_valid)
def norm0846 : NormCertificate := Strichartz.RadialFast30.norm0846.slow
theorem norm0846_valid : norm0846.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0846.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0846 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm0846_valid)
def norm0847 : NormCertificate := Strichartz.RadialFast30.norm0847.slow
theorem norm0847_valid : norm0847.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0847.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0847 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm0847_valid)
def norm0848 : NormCertificate := Strichartz.RadialFast30.norm0848.slow
theorem norm0848_valid : norm0848.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0848.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0848 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm0848_valid)
def norm0849 : NormCertificate := Strichartz.RadialFast30.norm0849.slow
theorem norm0849_valid : norm0849.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0849.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0849 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm0849_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
