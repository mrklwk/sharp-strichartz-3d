module

public import Strichartz.RadialFast30Batch074
import all Strichartz.RadialFast30Batch074
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0740 : NormCertificate := Strichartz.RadialFast30.norm0740.slow
theorem norm0740_valid : norm0740.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0740.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0740 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm0740_valid)
def norm0741 : NormCertificate := Strichartz.RadialFast30.norm0741.slow
theorem norm0741_valid : norm0741.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0741.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0741 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm0741_valid)
def norm0742 : NormCertificate := Strichartz.RadialFast30.norm0742.slow
theorem norm0742_valid : norm0742.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0742.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0742 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm0742_valid)
def norm0743 : NormCertificate := Strichartz.RadialFast30.norm0743.slow
theorem norm0743_valid : norm0743.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0743.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0743 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm0743_valid)
def norm0744 : NormCertificate := Strichartz.RadialFast30.norm0744.slow
theorem norm0744_valid : norm0744.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0744.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0744 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm0744_valid)
def norm0745 : NormCertificate := Strichartz.RadialFast30.norm0745.slow
theorem norm0745_valid : norm0745.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0745.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0745 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm0745_valid)
def norm0746 : NormCertificate := Strichartz.RadialFast30.norm0746.slow
theorem norm0746_valid : norm0746.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0746.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0746 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm0746_valid)
def norm0747 : NormCertificate := Strichartz.RadialFast30.norm0747.slow
theorem norm0747_valid : norm0747.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0747.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0747 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm0747_valid)
def norm0748 : NormCertificate := Strichartz.RadialFast30.norm0748.slow
theorem norm0748_valid : norm0748.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0748.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0748 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm0748_valid)
def norm0749 : NormCertificate := Strichartz.RadialFast30.norm0749.slow
theorem norm0749_valid : norm0749.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0749.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0749 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm0749_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
