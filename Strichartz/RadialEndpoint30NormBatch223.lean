module

public import Strichartz.RadialFast30Batch223
import all Strichartz.RadialFast30Batch223
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2230 : NormCertificate := Strichartz.RadialFast30.norm2230.slow
theorem norm2230_valid : norm2230.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2230.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2230 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2230_valid)
def norm2231 : NormCertificate := Strichartz.RadialFast30.norm2231.slow
theorem norm2231_valid : norm2231.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2231.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2231 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2231_valid)
def norm2232 : NormCertificate := Strichartz.RadialFast30.norm2232.slow
theorem norm2232_valid : norm2232.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2232.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2232 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2232_valid)
def norm2233 : NormCertificate := Strichartz.RadialFast30.norm2233.slow
theorem norm2233_valid : norm2233.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2233.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2233 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2233_valid)
def norm2234 : NormCertificate := Strichartz.RadialFast30.norm2234.slow
theorem norm2234_valid : norm2234.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2234.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2234 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2234_valid)
def norm2235 : NormCertificate := Strichartz.RadialFast30.norm2235.slow
theorem norm2235_valid : norm2235.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2235.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2235 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2235_valid)
def norm2236 : NormCertificate := Strichartz.RadialFast30.norm2236.slow
theorem norm2236_valid : norm2236.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2236.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2236 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2236_valid)
def norm2237 : NormCertificate := Strichartz.RadialFast30.norm2237.slow
theorem norm2237_valid : norm2237.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2237.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2237 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2237_valid)
def norm2238 : NormCertificate := Strichartz.RadialFast30.norm2238.slow
theorem norm2238_valid : norm2238.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2238.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2238 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2238_valid)
def norm2239 : NormCertificate := Strichartz.RadialFast30.norm2239.slow
theorem norm2239_valid : norm2239.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2239.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2239 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2239_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
