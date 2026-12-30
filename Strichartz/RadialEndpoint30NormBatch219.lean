module

public import Strichartz.RadialFast30Batch219
import all Strichartz.RadialFast30Batch219
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2190 : NormCertificate := Strichartz.RadialFast30.norm2190.slow
theorem norm2190_valid : norm2190.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2190.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2190 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2190_valid)
def norm2191 : NormCertificate := Strichartz.RadialFast30.norm2191.slow
theorem norm2191_valid : norm2191.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2191.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2191 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2191_valid)
def norm2192 : NormCertificate := Strichartz.RadialFast30.norm2192.slow
theorem norm2192_valid : norm2192.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2192.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2192 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2192_valid)
def norm2193 : NormCertificate := Strichartz.RadialFast30.norm2193.slow
theorem norm2193_valid : norm2193.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2193.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2193 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm2193_valid)
def norm2194 : NormCertificate := Strichartz.RadialFast30.norm2194.slow
theorem norm2194_valid : norm2194.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2194.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2194 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2194_valid)
def norm2195 : NormCertificate := Strichartz.RadialFast30.norm2195.slow
theorem norm2195_valid : norm2195.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2195.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2195 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2195_valid)
def norm2196 : NormCertificate := Strichartz.RadialFast30.norm2196.slow
theorem norm2196_valid : norm2196.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2196.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2196 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2196_valid)
def norm2197 : NormCertificate := Strichartz.RadialFast30.norm2197.slow
theorem norm2197_valid : norm2197.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2197.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2197 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2197_valid)
def norm2198 : NormCertificate := Strichartz.RadialFast30.norm2198.slow
theorem norm2198_valid : norm2198.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2198.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2198 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2198_valid)
def norm2199 : NormCertificate := Strichartz.RadialFast30.norm2199.slow
theorem norm2199_valid : norm2199.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2199.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2199 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm2199_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
