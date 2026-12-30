module

public import Strichartz.RadialFast30Batch077
import all Strichartz.RadialFast30Batch077
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0770 : NormCertificate := Strichartz.RadialFast30.norm0770.slow
theorem norm0770_valid : norm0770.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0770.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0770 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm0770_valid)
def norm0771 : NormCertificate := Strichartz.RadialFast30.norm0771.slow
theorem norm0771_valid : norm0771.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0771.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0771 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm0771_valid)
def norm0772 : NormCertificate := Strichartz.RadialFast30.norm0772.slow
theorem norm0772_valid : norm0772.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0772.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0772 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm0772_valid)
def norm0773 : NormCertificate := Strichartz.RadialFast30.norm0773.slow
theorem norm0773_valid : norm0773.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0773.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0773 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm0773_valid)
def norm0774 : NormCertificate := Strichartz.RadialFast30.norm0774.slow
theorem norm0774_valid : norm0774.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0774.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0774 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0774_valid)
def norm0775 : NormCertificate := Strichartz.RadialFast30.norm0775.slow
theorem norm0775_valid : norm0775.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0775.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0775 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0775_valid)
def norm0776 : NormCertificate := Strichartz.RadialFast30.norm0776.slow
theorem norm0776_valid : norm0776.Valid arc101 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0776.Valid a) fast_arc101)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0776 Strichartz.RadialFast30.arc101 Strichartz.RadialFast30.norm0776_valid)
def norm0777 : NormCertificate := Strichartz.RadialFast30.norm0777.slow
theorem norm0777_valid : norm0777.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0777.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0777 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0777_valid)
def norm0778 : NormCertificate := Strichartz.RadialFast30.norm0778.slow
theorem norm0778_valid : norm0778.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0778.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0778 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0778_valid)
def norm0779 : NormCertificate := Strichartz.RadialFast30.norm0779.slow
theorem norm0779_valid : norm0779.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0779.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0779 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0779_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
