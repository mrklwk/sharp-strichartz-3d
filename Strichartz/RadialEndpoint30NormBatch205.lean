module

public import Strichartz.RadialFast30Batch205
import all Strichartz.RadialFast30Batch205
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2050 : NormCertificate := Strichartz.RadialFast30.norm2050.slow
theorem norm2050_valid : norm2050.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2050.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2050 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2050_valid)
def norm2051 : NormCertificate := Strichartz.RadialFast30.norm2051.slow
theorem norm2051_valid : norm2051.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2051.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2051 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2051_valid)
def norm2052 : NormCertificate := Strichartz.RadialFast30.norm2052.slow
theorem norm2052_valid : norm2052.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2052.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2052 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2052_valid)
def norm2053 : NormCertificate := Strichartz.RadialFast30.norm2053.slow
theorem norm2053_valid : norm2053.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2053.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2053 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2053_valid)
def norm2054 : NormCertificate := Strichartz.RadialFast30.norm2054.slow
theorem norm2054_valid : norm2054.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2054.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2054 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2054_valid)
def norm2055 : NormCertificate := Strichartz.RadialFast30.norm2055.slow
theorem norm2055_valid : norm2055.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2055.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2055 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2055_valid)
def norm2056 : NormCertificate := Strichartz.RadialFast30.norm2056.slow
theorem norm2056_valid : norm2056.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2056.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2056 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2056_valid)
def norm2057 : NormCertificate := Strichartz.RadialFast30.norm2057.slow
theorem norm2057_valid : norm2057.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2057.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2057 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2057_valid)
def norm2058 : NormCertificate := Strichartz.RadialFast30.norm2058.slow
theorem norm2058_valid : norm2058.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2058.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2058 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2058_valid)
def norm2059 : NormCertificate := Strichartz.RadialFast30.norm2059.slow
theorem norm2059_valid : norm2059.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2059.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2059 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2059_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
