module

public import Strichartz.RadialFast30Batch209
import all Strichartz.RadialFast30Batch209
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2090 : NormCertificate := Strichartz.RadialFast30.norm2090.slow
theorem norm2090_valid : norm2090.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2090.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2090 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2090_valid)
def norm2091 : NormCertificate := Strichartz.RadialFast30.norm2091.slow
theorem norm2091_valid : norm2091.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2091.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2091 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2091_valid)
def norm2092 : NormCertificate := Strichartz.RadialFast30.norm2092.slow
theorem norm2092_valid : norm2092.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2092.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2092 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2092_valid)
def norm2093 : NormCertificate := Strichartz.RadialFast30.norm2093.slow
theorem norm2093_valid : norm2093.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2093.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2093 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2093_valid)
def norm2094 : NormCertificate := Strichartz.RadialFast30.norm2094.slow
theorem norm2094_valid : norm2094.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2094.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2094 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2094_valid)
def norm2095 : NormCertificate := Strichartz.RadialFast30.norm2095.slow
theorem norm2095_valid : norm2095.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2095.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2095 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2095_valid)
def norm2096 : NormCertificate := Strichartz.RadialFast30.norm2096.slow
theorem norm2096_valid : norm2096.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2096.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2096 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2096_valid)
def norm2097 : NormCertificate := Strichartz.RadialFast30.norm2097.slow
theorem norm2097_valid : norm2097.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2097.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2097 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2097_valid)
def norm2098 : NormCertificate := Strichartz.RadialFast30.norm2098.slow
theorem norm2098_valid : norm2098.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2098.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2098 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2098_valid)
def norm2099 : NormCertificate := Strichartz.RadialFast30.norm2099.slow
theorem norm2099_valid : norm2099.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2099.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2099 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2099_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
