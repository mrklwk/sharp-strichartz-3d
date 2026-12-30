module

public import Strichartz.RadialFast30Batch072
import all Strichartz.RadialFast30Batch072
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0720 : NormCertificate := Strichartz.RadialFast30.norm0720.slow
theorem norm0720_valid : norm0720.Valid arc097 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0720.Valid a) fast_arc097)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0720 Strichartz.RadialFast30.arc097 Strichartz.RadialFast30.norm0720_valid)
def norm0721 : NormCertificate := Strichartz.RadialFast30.norm0721.slow
theorem norm0721_valid : norm0721.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0721.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0721 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0721_valid)
def norm0722 : NormCertificate := Strichartz.RadialFast30.norm0722.slow
theorem norm0722_valid : norm0722.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0722.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0722 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0722_valid)
def norm0723 : NormCertificate := Strichartz.RadialFast30.norm0723.slow
theorem norm0723_valid : norm0723.Valid arc101 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0723.Valid a) fast_arc101)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0723 Strichartz.RadialFast30.arc101 Strichartz.RadialFast30.norm0723_valid)
def norm0724 : NormCertificate := Strichartz.RadialFast30.norm0724.slow
theorem norm0724_valid : norm0724.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0724.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0724 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0724_valid)
def norm0725 : NormCertificate := Strichartz.RadialFast30.norm0725.slow
theorem norm0725_valid : norm0725.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0725.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0725 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0725_valid)
def norm0726 : NormCertificate := Strichartz.RadialFast30.norm0726.slow
theorem norm0726_valid : norm0726.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0726.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0726 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0726_valid)
def norm0727 : NormCertificate := Strichartz.RadialFast30.norm0727.slow
theorem norm0727_valid : norm0727.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0727.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0727 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0727_valid)
def norm0728 : NormCertificate := Strichartz.RadialFast30.norm0728.slow
theorem norm0728_valid : norm0728.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0728.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0728 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0728_valid)
def norm0729 : NormCertificate := Strichartz.RadialFast30.norm0729.slow
theorem norm0729_valid : norm0729.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0729.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0729 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0729_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
