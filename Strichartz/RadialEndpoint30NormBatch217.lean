module

public import Strichartz.RadialFast30Batch217
import all Strichartz.RadialFast30Batch217
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2170 : NormCertificate := Strichartz.RadialFast30.norm2170.slow
theorem norm2170_valid : norm2170.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2170.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2170 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm2170_valid)
def norm2171 : NormCertificate := Strichartz.RadialFast30.norm2171.slow
theorem norm2171_valid : norm2171.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2171.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2171 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2171_valid)
def norm2172 : NormCertificate := Strichartz.RadialFast30.norm2172.slow
theorem norm2172_valid : norm2172.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2172.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2172 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2172_valid)
def norm2173 : NormCertificate := Strichartz.RadialFast30.norm2173.slow
theorem norm2173_valid : norm2173.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2173.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2173 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2173_valid)
def norm2174 : NormCertificate := Strichartz.RadialFast30.norm2174.slow
theorem norm2174_valid : norm2174.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2174.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2174 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2174_valid)
def norm2175 : NormCertificate := Strichartz.RadialFast30.norm2175.slow
theorem norm2175_valid : norm2175.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2175.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2175 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2175_valid)
def norm2176 : NormCertificate := Strichartz.RadialFast30.norm2176.slow
theorem norm2176_valid : norm2176.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2176.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2176 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2176_valid)
def norm2177 : NormCertificate := Strichartz.RadialFast30.norm2177.slow
theorem norm2177_valid : norm2177.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2177.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2177 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2177_valid)
def norm2178 : NormCertificate := Strichartz.RadialFast30.norm2178.slow
theorem norm2178_valid : norm2178.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2178.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2178 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2178_valid)
def norm2179 : NormCertificate := Strichartz.RadialFast30.norm2179.slow
theorem norm2179_valid : norm2179.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2179.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2179 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2179_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
