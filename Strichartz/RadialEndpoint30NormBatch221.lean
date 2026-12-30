module

public import Strichartz.RadialFast30Batch221
import all Strichartz.RadialFast30Batch221
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2210 : NormCertificate := Strichartz.RadialFast30.norm2210.slow
theorem norm2210_valid : norm2210.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2210.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2210 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2210_valid)
def norm2211 : NormCertificate := Strichartz.RadialFast30.norm2211.slow
theorem norm2211_valid : norm2211.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2211.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2211 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2211_valid)
def norm2212 : NormCertificate := Strichartz.RadialFast30.norm2212.slow
theorem norm2212_valid : norm2212.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2212.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2212 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2212_valid)
def norm2213 : NormCertificate := Strichartz.RadialFast30.norm2213.slow
theorem norm2213_valid : norm2213.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2213.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2213 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2213_valid)
def norm2214 : NormCertificate := Strichartz.RadialFast30.norm2214.slow
theorem norm2214_valid : norm2214.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2214.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2214 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2214_valid)
def norm2215 : NormCertificate := Strichartz.RadialFast30.norm2215.slow
theorem norm2215_valid : norm2215.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2215.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2215 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2215_valid)
def norm2216 : NormCertificate := Strichartz.RadialFast30.norm2216.slow
theorem norm2216_valid : norm2216.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2216.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2216 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2216_valid)
def norm2217 : NormCertificate := Strichartz.RadialFast30.norm2217.slow
theorem norm2217_valid : norm2217.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2217.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2217 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2217_valid)
def norm2218 : NormCertificate := Strichartz.RadialFast30.norm2218.slow
theorem norm2218_valid : norm2218.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2218.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2218 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2218_valid)
def norm2219 : NormCertificate := Strichartz.RadialFast30.norm2219.slow
theorem norm2219_valid : norm2219.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2219.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2219 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2219_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
