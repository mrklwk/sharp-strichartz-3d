module

public import Strichartz.RadialFast30Batch208
import all Strichartz.RadialFast30Batch208
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2080 : NormCertificate := Strichartz.RadialFast30.norm2080.slow
theorem norm2080_valid : norm2080.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2080.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2080 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2080_valid)
def norm2081 : NormCertificate := Strichartz.RadialFast30.norm2081.slow
theorem norm2081_valid : norm2081.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2081.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2081 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2081_valid)
def norm2082 : NormCertificate := Strichartz.RadialFast30.norm2082.slow
theorem norm2082_valid : norm2082.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2082.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2082 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2082_valid)
def norm2083 : NormCertificate := Strichartz.RadialFast30.norm2083.slow
theorem norm2083_valid : norm2083.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2083.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2083 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2083_valid)
def norm2084 : NormCertificate := Strichartz.RadialFast30.norm2084.slow
theorem norm2084_valid : norm2084.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2084.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2084 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm2084_valid)
def norm2085 : NormCertificate := Strichartz.RadialFast30.norm2085.slow
theorem norm2085_valid : norm2085.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2085.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2085 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2085_valid)
def norm2086 : NormCertificate := Strichartz.RadialFast30.norm2086.slow
theorem norm2086_valid : norm2086.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2086.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2086 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2086_valid)
def norm2087 : NormCertificate := Strichartz.RadialFast30.norm2087.slow
theorem norm2087_valid : norm2087.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2087.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2087 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2087_valid)
def norm2088 : NormCertificate := Strichartz.RadialFast30.norm2088.slow
theorem norm2088_valid : norm2088.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2088.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2088 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2088_valid)
def norm2089 : NormCertificate := Strichartz.RadialFast30.norm2089.slow
theorem norm2089_valid : norm2089.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2089.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2089 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2089_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
