module

public import Strichartz.RadialFast30Batch093
import all Strichartz.RadialFast30Batch093
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0930 : NormCertificate := Strichartz.RadialFast30.norm0930.slow
theorem norm0930_valid : norm0930.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0930.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0930 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0930_valid)
def norm0931 : NormCertificate := Strichartz.RadialFast30.norm0931.slow
theorem norm0931_valid : norm0931.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0931.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0931 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0931_valid)
def norm0932 : NormCertificate := Strichartz.RadialFast30.norm0932.slow
theorem norm0932_valid : norm0932.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0932.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0932 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm0932_valid)
def norm0933 : NormCertificate := Strichartz.RadialFast30.norm0933.slow
theorem norm0933_valid : norm0933.Valid arc104 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0933.Valid a) fast_arc104)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0933 Strichartz.RadialFast30.arc104 Strichartz.RadialFast30.norm0933_valid)
def norm0934 : NormCertificate := Strichartz.RadialFast30.norm0934.slow
theorem norm0934_valid : norm0934.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0934.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0934 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm0934_valid)
def norm0935 : NormCertificate := Strichartz.RadialFast30.norm0935.slow
theorem norm0935_valid : norm0935.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0935.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0935 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0935_valid)
def norm0936 : NormCertificate := Strichartz.RadialFast30.norm0936.slow
theorem norm0936_valid : norm0936.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0936.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0936 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0936_valid)
def norm0937 : NormCertificate := Strichartz.RadialFast30.norm0937.slow
theorem norm0937_valid : norm0937.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0937.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0937 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0937_valid)
def norm0938 : NormCertificate := Strichartz.RadialFast30.norm0938.slow
theorem norm0938_valid : norm0938.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0938.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0938 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm0938_valid)
def norm0939 : NormCertificate := Strichartz.RadialFast30.norm0939.slow
theorem norm0939_valid : norm0939.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0939.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0939 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0939_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
