module

public import Strichartz.RadialFast30Batch092
import all Strichartz.RadialFast30Batch092
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0920 : NormCertificate := Strichartz.RadialFast30.norm0920.slow
theorem norm0920_valid : norm0920.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0920.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0920 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm0920_valid)
def norm0921 : NormCertificate := Strichartz.RadialFast30.norm0921.slow
theorem norm0921_valid : norm0921.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0921.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0921 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm0921_valid)
def norm0922 : NormCertificate := Strichartz.RadialFast30.norm0922.slow
theorem norm0922_valid : norm0922.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0922.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0922 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm0922_valid)
def norm0923 : NormCertificate := Strichartz.RadialFast30.norm0923.slow
theorem norm0923_valid : norm0923.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0923.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0923 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm0923_valid)
def norm0924 : NormCertificate := Strichartz.RadialFast30.norm0924.slow
theorem norm0924_valid : norm0924.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0924.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0924 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm0924_valid)
def norm0925 : NormCertificate := Strichartz.RadialFast30.norm0925.slow
theorem norm0925_valid : norm0925.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0925.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0925 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm0925_valid)
def norm0926 : NormCertificate := Strichartz.RadialFast30.norm0926.slow
theorem norm0926_valid : norm0926.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0926.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0926 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm0926_valid)
def norm0927 : NormCertificate := Strichartz.RadialFast30.norm0927.slow
theorem norm0927_valid : norm0927.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0927.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0927 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm0927_valid)
def norm0928 : NormCertificate := Strichartz.RadialFast30.norm0928.slow
theorem norm0928_valid : norm0928.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0928.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0928 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm0928_valid)
def norm0929 : NormCertificate := Strichartz.RadialFast30.norm0929.slow
theorem norm0929_valid : norm0929.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0929.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0929 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm0929_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
