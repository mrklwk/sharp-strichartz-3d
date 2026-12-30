module

public import Strichartz.RadialFast30Batch214
import all Strichartz.RadialFast30Batch214
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2140 : NormCertificate := Strichartz.RadialFast30.norm2140.slow
theorem norm2140_valid : norm2140.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2140.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2140 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2140_valid)
def norm2141 : NormCertificate := Strichartz.RadialFast30.norm2141.slow
theorem norm2141_valid : norm2141.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2141.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2141 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2141_valid)
def norm2142 : NormCertificate := Strichartz.RadialFast30.norm2142.slow
theorem norm2142_valid : norm2142.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2142.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2142 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2142_valid)
def norm2143 : NormCertificate := Strichartz.RadialFast30.norm2143.slow
theorem norm2143_valid : norm2143.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2143.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2143 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2143_valid)
def norm2144 : NormCertificate := Strichartz.RadialFast30.norm2144.slow
theorem norm2144_valid : norm2144.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2144.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2144 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2144_valid)
def norm2145 : NormCertificate := Strichartz.RadialFast30.norm2145.slow
theorem norm2145_valid : norm2145.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2145.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2145 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2145_valid)
def norm2146 : NormCertificate := Strichartz.RadialFast30.norm2146.slow
theorem norm2146_valid : norm2146.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2146.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2146 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2146_valid)
def norm2147 : NormCertificate := Strichartz.RadialFast30.norm2147.slow
theorem norm2147_valid : norm2147.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2147.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2147 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2147_valid)
def norm2148 : NormCertificate := Strichartz.RadialFast30.norm2148.slow
theorem norm2148_valid : norm2148.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2148.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2148 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2148_valid)
def norm2149 : NormCertificate := Strichartz.RadialFast30.norm2149.slow
theorem norm2149_valid : norm2149.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2149.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2149 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2149_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
