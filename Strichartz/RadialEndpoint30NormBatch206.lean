module

public import Strichartz.RadialFast30Batch206
import all Strichartz.RadialFast30Batch206
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2060 : NormCertificate := Strichartz.RadialFast30.norm2060.slow
theorem norm2060_valid : norm2060.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2060.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2060 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2060_valid)
def norm2061 : NormCertificate := Strichartz.RadialFast30.norm2061.slow
theorem norm2061_valid : norm2061.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2061.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2061 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2061_valid)
def norm2062 : NormCertificate := Strichartz.RadialFast30.norm2062.slow
theorem norm2062_valid : norm2062.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2062.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2062 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm2062_valid)
def norm2063 : NormCertificate := Strichartz.RadialFast30.norm2063.slow
theorem norm2063_valid : norm2063.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2063.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2063 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2063_valid)
def norm2064 : NormCertificate := Strichartz.RadialFast30.norm2064.slow
theorem norm2064_valid : norm2064.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2064.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2064 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2064_valid)
def norm2065 : NormCertificate := Strichartz.RadialFast30.norm2065.slow
theorem norm2065_valid : norm2065.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2065.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2065 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2065_valid)
def norm2066 : NormCertificate := Strichartz.RadialFast30.norm2066.slow
theorem norm2066_valid : norm2066.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2066.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2066 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2066_valid)
def norm2067 : NormCertificate := Strichartz.RadialFast30.norm2067.slow
theorem norm2067_valid : norm2067.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2067.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2067 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2067_valid)
def norm2068 : NormCertificate := Strichartz.RadialFast30.norm2068.slow
theorem norm2068_valid : norm2068.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2068.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2068 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm2068_valid)
def norm2069 : NormCertificate := Strichartz.RadialFast30.norm2069.slow
theorem norm2069_valid : norm2069.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2069.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2069 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2069_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
