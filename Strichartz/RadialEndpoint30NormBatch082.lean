module

public import Strichartz.RadialFast30Batch082
import all Strichartz.RadialFast30Batch082
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0820 : NormCertificate := Strichartz.RadialFast30.norm0820.slow
theorem norm0820_valid : norm0820.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0820.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0820 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm0820_valid)
def norm0821 : NormCertificate := Strichartz.RadialFast30.norm0821.slow
theorem norm0821_valid : norm0821.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0821.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0821 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm0821_valid)
def norm0822 : NormCertificate := Strichartz.RadialFast30.norm0822.slow
theorem norm0822_valid : norm0822.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0822.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0822 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm0822_valid)
def norm0823 : NormCertificate := Strichartz.RadialFast30.norm0823.slow
theorem norm0823_valid : norm0823.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0823.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0823 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm0823_valid)
def norm0824 : NormCertificate := Strichartz.RadialFast30.norm0824.slow
theorem norm0824_valid : norm0824.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0824.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0824 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm0824_valid)
def norm0825 : NormCertificate := Strichartz.RadialFast30.norm0825.slow
theorem norm0825_valid : norm0825.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0825.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0825 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm0825_valid)
def norm0826 : NormCertificate := Strichartz.RadialFast30.norm0826.slow
theorem norm0826_valid : norm0826.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0826.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0826 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0826_valid)
def norm0827 : NormCertificate := Strichartz.RadialFast30.norm0827.slow
theorem norm0827_valid : norm0827.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0827.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0827 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0827_valid)
def norm0828 : NormCertificate := Strichartz.RadialFast30.norm0828.slow
theorem norm0828_valid : norm0828.Valid arc101 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0828.Valid a) fast_arc101)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0828 Strichartz.RadialFast30.arc101 Strichartz.RadialFast30.norm0828_valid)
def norm0829 : NormCertificate := Strichartz.RadialFast30.norm0829.slow
theorem norm0829_valid : norm0829.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0829.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0829 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0829_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
