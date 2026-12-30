module

public import Strichartz.RadialFast30Batch196
import all Strichartz.RadialFast30Batch196
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1960 : NormCertificate := Strichartz.RadialFast30.norm1960.slow
theorem norm1960_valid : norm1960.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1960.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1960 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1960_valid)
def norm1961 : NormCertificate := Strichartz.RadialFast30.norm1961.slow
theorem norm1961_valid : norm1961.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1961.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1961 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1961_valid)
def norm1962 : NormCertificate := Strichartz.RadialFast30.norm1962.slow
theorem norm1962_valid : norm1962.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1962.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1962 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1962_valid)
def norm1963 : NormCertificate := Strichartz.RadialFast30.norm1963.slow
theorem norm1963_valid : norm1963.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1963.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1963 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1963_valid)
def norm1964 : NormCertificate := Strichartz.RadialFast30.norm1964.slow
theorem norm1964_valid : norm1964.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1964.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1964 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1964_valid)
def norm1965 : NormCertificate := Strichartz.RadialFast30.norm1965.slow
theorem norm1965_valid : norm1965.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1965.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1965 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm1965_valid)
def norm1966 : NormCertificate := Strichartz.RadialFast30.norm1966.slow
theorem norm1966_valid : norm1966.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1966.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1966 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1966_valid)
def norm1967 : NormCertificate := Strichartz.RadialFast30.norm1967.slow
theorem norm1967_valid : norm1967.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1967.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1967 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1967_valid)
def norm1968 : NormCertificate := Strichartz.RadialFast30.norm1968.slow
theorem norm1968_valid : norm1968.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1968.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1968 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1968_valid)
def norm1969 : NormCertificate := Strichartz.RadialFast30.norm1969.slow
theorem norm1969_valid : norm1969.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1969.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1969 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1969_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
