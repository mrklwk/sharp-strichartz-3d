module

public import Strichartz.RadialFast30Batch088
import all Strichartz.RadialFast30Batch088
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0880 : NormCertificate := Strichartz.RadialFast30.norm0880.slow
theorem norm0880_valid : norm0880.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0880.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0880 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0880_valid)
def norm0881 : NormCertificate := Strichartz.RadialFast30.norm0881.slow
theorem norm0881_valid : norm0881.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0881.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0881 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0881_valid)
def norm0882 : NormCertificate := Strichartz.RadialFast30.norm0882.slow
theorem norm0882_valid : norm0882.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0882.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0882 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0882_valid)
def norm0883 : NormCertificate := Strichartz.RadialFast30.norm0883.slow
theorem norm0883_valid : norm0883.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0883.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0883 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0883_valid)
def norm0884 : NormCertificate := Strichartz.RadialFast30.norm0884.slow
theorem norm0884_valid : norm0884.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0884.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0884 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0884_valid)
def norm0885 : NormCertificate := Strichartz.RadialFast30.norm0885.slow
theorem norm0885_valid : norm0885.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0885.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0885 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0885_valid)
def norm0886 : NormCertificate := Strichartz.RadialFast30.norm0886.slow
theorem norm0886_valid : norm0886.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0886.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0886 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm0886_valid)
def norm0887 : NormCertificate := Strichartz.RadialFast30.norm0887.slow
theorem norm0887_valid : norm0887.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0887.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0887 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0887_valid)
def norm0888 : NormCertificate := Strichartz.RadialFast30.norm0888.slow
theorem norm0888_valid : norm0888.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0888.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0888 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0888_valid)
def norm0889 : NormCertificate := Strichartz.RadialFast30.norm0889.slow
theorem norm0889_valid : norm0889.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0889.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0889 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0889_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
