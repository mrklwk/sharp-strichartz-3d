module

public import Strichartz.RadialFast30Batch085
import all Strichartz.RadialFast30Batch085
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0850 : NormCertificate := Strichartz.RadialFast30.norm0850.slow
theorem norm0850_valid : norm0850.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0850.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0850 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm0850_valid)
def norm0851 : NormCertificate := Strichartz.RadialFast30.norm0851.slow
theorem norm0851_valid : norm0851.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0851.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0851 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm0851_valid)
def norm0852 : NormCertificate := Strichartz.RadialFast30.norm0852.slow
theorem norm0852_valid : norm0852.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0852.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0852 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm0852_valid)
def norm0853 : NormCertificate := Strichartz.RadialFast30.norm0853.slow
theorem norm0853_valid : norm0853.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0853.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0853 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm0853_valid)
def norm0854 : NormCertificate := Strichartz.RadialFast30.norm0854.slow
theorem norm0854_valid : norm0854.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0854.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0854 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm0854_valid)
def norm0855 : NormCertificate := Strichartz.RadialFast30.norm0855.slow
theorem norm0855_valid : norm0855.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0855.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0855 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm0855_valid)
def norm0856 : NormCertificate := Strichartz.RadialFast30.norm0856.slow
theorem norm0856_valid : norm0856.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0856.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0856 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm0856_valid)
def norm0857 : NormCertificate := Strichartz.RadialFast30.norm0857.slow
theorem norm0857_valid : norm0857.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0857.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0857 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm0857_valid)
def norm0858 : NormCertificate := Strichartz.RadialFast30.norm0858.slow
theorem norm0858_valid : norm0858.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0858.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0858 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm0858_valid)
def norm0859 : NormCertificate := Strichartz.RadialFast30.norm0859.slow
theorem norm0859_valid : norm0859.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0859.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0859 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm0859_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
