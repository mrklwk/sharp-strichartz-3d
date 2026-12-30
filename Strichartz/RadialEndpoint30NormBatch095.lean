module

public import Strichartz.RadialFast30Batch095
import all Strichartz.RadialFast30Batch095
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0950 : NormCertificate := Strichartz.RadialFast30.norm0950.slow
theorem norm0950_valid : norm0950.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0950.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0950 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm0950_valid)
def norm0951 : NormCertificate := Strichartz.RadialFast30.norm0951.slow
theorem norm0951_valid : norm0951.Valid arc028 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0951.Valid a) fast_arc028)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0951 Strichartz.RadialFast30.arc028 Strichartz.RadialFast30.norm0951_valid)
def norm0952 : NormCertificate := Strichartz.RadialFast30.norm0952.slow
theorem norm0952_valid : norm0952.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0952.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0952 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm0952_valid)
def norm0953 : NormCertificate := Strichartz.RadialFast30.norm0953.slow
theorem norm0953_valid : norm0953.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0953.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0953 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm0953_valid)
def norm0954 : NormCertificate := Strichartz.RadialFast30.norm0954.slow
theorem norm0954_valid : norm0954.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0954.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0954 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm0954_valid)
def norm0955 : NormCertificate := Strichartz.RadialFast30.norm0955.slow
theorem norm0955_valid : norm0955.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0955.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0955 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm0955_valid)
def norm0956 : NormCertificate := Strichartz.RadialFast30.norm0956.slow
theorem norm0956_valid : norm0956.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0956.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0956 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm0956_valid)
def norm0957 : NormCertificate := Strichartz.RadialFast30.norm0957.slow
theorem norm0957_valid : norm0957.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0957.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0957 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm0957_valid)
def norm0958 : NormCertificate := Strichartz.RadialFast30.norm0958.slow
theorem norm0958_valid : norm0958.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0958.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0958 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm0958_valid)
def norm0959 : NormCertificate := Strichartz.RadialFast30.norm0959.slow
theorem norm0959_valid : norm0959.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0959.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0959 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm0959_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
