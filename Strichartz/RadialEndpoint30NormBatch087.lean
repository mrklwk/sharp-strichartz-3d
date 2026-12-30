module

public import Strichartz.RadialFast30Batch087
import all Strichartz.RadialFast30Batch087
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0870 : NormCertificate := Strichartz.RadialFast30.norm0870.slow
theorem norm0870_valid : norm0870.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0870.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0870 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm0870_valid)
def norm0871 : NormCertificate := Strichartz.RadialFast30.norm0871.slow
theorem norm0871_valid : norm0871.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0871.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0871 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm0871_valid)
def norm0872 : NormCertificate := Strichartz.RadialFast30.norm0872.slow
theorem norm0872_valid : norm0872.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0872.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0872 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm0872_valid)
def norm0873 : NormCertificate := Strichartz.RadialFast30.norm0873.slow
theorem norm0873_valid : norm0873.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0873.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0873 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm0873_valid)
def norm0874 : NormCertificate := Strichartz.RadialFast30.norm0874.slow
theorem norm0874_valid : norm0874.Valid arc089 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0874.Valid a) fast_arc089)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0874 Strichartz.RadialFast30.arc089 Strichartz.RadialFast30.norm0874_valid)
def norm0875 : NormCertificate := Strichartz.RadialFast30.norm0875.slow
theorem norm0875_valid : norm0875.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0875.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0875 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm0875_valid)
def norm0876 : NormCertificate := Strichartz.RadialFast30.norm0876.slow
theorem norm0876_valid : norm0876.Valid arc093 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0876.Valid a) fast_arc093)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0876 Strichartz.RadialFast30.arc093 Strichartz.RadialFast30.norm0876_valid)
def norm0877 : NormCertificate := Strichartz.RadialFast30.norm0877.slow
theorem norm0877_valid : norm0877.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0877.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0877 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm0877_valid)
def norm0878 : NormCertificate := Strichartz.RadialFast30.norm0878.slow
theorem norm0878_valid : norm0878.Valid arc098 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0878.Valid a) fast_arc098)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0878 Strichartz.RadialFast30.arc098 Strichartz.RadialFast30.norm0878_valid)
def norm0879 : NormCertificate := Strichartz.RadialFast30.norm0879.slow
theorem norm0879_valid : norm0879.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0879.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0879 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm0879_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
