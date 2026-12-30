module

public import Strichartz.RadialFast30Batch220
import all Strichartz.RadialFast30Batch220
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2200 : NormCertificate := Strichartz.RadialFast30.norm2200.slow
theorem norm2200_valid : norm2200.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2200.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2200 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2200_valid)
def norm2201 : NormCertificate := Strichartz.RadialFast30.norm2201.slow
theorem norm2201_valid : norm2201.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2201.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2201 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2201_valid)
def norm2202 : NormCertificate := Strichartz.RadialFast30.norm2202.slow
theorem norm2202_valid : norm2202.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2202.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2202 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2202_valid)
def norm2203 : NormCertificate := Strichartz.RadialFast30.norm2203.slow
theorem norm2203_valid : norm2203.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2203.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2203 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2203_valid)
def norm2204 : NormCertificate := Strichartz.RadialFast30.norm2204.slow
theorem norm2204_valid : norm2204.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2204.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2204 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2204_valid)
def norm2205 : NormCertificate := Strichartz.RadialFast30.norm2205.slow
theorem norm2205_valid : norm2205.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2205.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2205 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2205_valid)
def norm2206 : NormCertificate := Strichartz.RadialFast30.norm2206.slow
theorem norm2206_valid : norm2206.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2206.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2206 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2206_valid)
def norm2207 : NormCertificate := Strichartz.RadialFast30.norm2207.slow
theorem norm2207_valid : norm2207.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2207.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2207 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2207_valid)
def norm2208 : NormCertificate := Strichartz.RadialFast30.norm2208.slow
theorem norm2208_valid : norm2208.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2208.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2208 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2208_valid)
def norm2209 : NormCertificate := Strichartz.RadialFast30.norm2209.slow
theorem norm2209_valid : norm2209.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2209.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2209 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2209_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
