module

public import Strichartz.RadialFast30Batch213
import all Strichartz.RadialFast30Batch213
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2130 : NormCertificate := Strichartz.RadialFast30.norm2130.slow
theorem norm2130_valid : norm2130.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2130.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2130 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2130_valid)
def norm2131 : NormCertificate := Strichartz.RadialFast30.norm2131.slow
theorem norm2131_valid : norm2131.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2131.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2131 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2131_valid)
def norm2132 : NormCertificate := Strichartz.RadialFast30.norm2132.slow
theorem norm2132_valid : norm2132.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2132.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2132 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2132_valid)
def norm2133 : NormCertificate := Strichartz.RadialFast30.norm2133.slow
theorem norm2133_valid : norm2133.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2133.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2133 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2133_valid)
def norm2134 : NormCertificate := Strichartz.RadialFast30.norm2134.slow
theorem norm2134_valid : norm2134.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2134.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2134 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2134_valid)
def norm2135 : NormCertificate := Strichartz.RadialFast30.norm2135.slow
theorem norm2135_valid : norm2135.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2135.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2135 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2135_valid)
def norm2136 : NormCertificate := Strichartz.RadialFast30.norm2136.slow
theorem norm2136_valid : norm2136.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2136.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2136 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2136_valid)
def norm2137 : NormCertificate := Strichartz.RadialFast30.norm2137.slow
theorem norm2137_valid : norm2137.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2137.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2137 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2137_valid)
def norm2138 : NormCertificate := Strichartz.RadialFast30.norm2138.slow
theorem norm2138_valid : norm2138.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2138.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2138 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2138_valid)
def norm2139 : NormCertificate := Strichartz.RadialFast30.norm2139.slow
theorem norm2139_valid : norm2139.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2139.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2139 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2139_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
