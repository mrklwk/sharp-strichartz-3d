module

public import Strichartz.RadialFast30Batch079
import all Strichartz.RadialFast30Batch079
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0790 : NormCertificate := Strichartz.RadialFast30.norm0790.slow
theorem norm0790_valid : norm0790.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0790.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0790 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm0790_valid)
def norm0791 : NormCertificate := Strichartz.RadialFast30.norm0791.slow
theorem norm0791_valid : norm0791.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0791.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0791 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm0791_valid)
def norm0792 : NormCertificate := Strichartz.RadialFast30.norm0792.slow
theorem norm0792_valid : norm0792.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0792.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0792 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm0792_valid)
def norm0793 : NormCertificate := Strichartz.RadialFast30.norm0793.slow
theorem norm0793_valid : norm0793.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0793.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0793 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm0793_valid)
def norm0794 : NormCertificate := Strichartz.RadialFast30.norm0794.slow
theorem norm0794_valid : norm0794.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0794.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0794 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm0794_valid)
def norm0795 : NormCertificate := Strichartz.RadialFast30.norm0795.slow
theorem norm0795_valid : norm0795.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0795.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0795 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm0795_valid)
def norm0796 : NormCertificate := Strichartz.RadialFast30.norm0796.slow
theorem norm0796_valid : norm0796.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0796.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0796 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm0796_valid)
def norm0797 : NormCertificate := Strichartz.RadialFast30.norm0797.slow
theorem norm0797_valid : norm0797.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0797.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0797 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm0797_valid)
def norm0798 : NormCertificate := Strichartz.RadialFast30.norm0798.slow
theorem norm0798_valid : norm0798.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0798.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0798 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm0798_valid)
def norm0799 : NormCertificate := Strichartz.RadialFast30.norm0799.slow
theorem norm0799_valid : norm0799.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0799.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0799 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm0799_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
