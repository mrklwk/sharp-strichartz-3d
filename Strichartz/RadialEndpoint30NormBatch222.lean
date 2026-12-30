module

public import Strichartz.RadialFast30Batch222
import all Strichartz.RadialFast30Batch222
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2220 : NormCertificate := Strichartz.RadialFast30.norm2220.slow
theorem norm2220_valid : norm2220.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2220.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2220 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2220_valid)
def norm2221 : NormCertificate := Strichartz.RadialFast30.norm2221.slow
theorem norm2221_valid : norm2221.Valid arc011 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2221.Valid a) fast_arc011)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2221 Strichartz.RadialFast30.arc011 Strichartz.RadialFast30.norm2221_valid)
def norm2222 : NormCertificate := Strichartz.RadialFast30.norm2222.slow
theorem norm2222_valid : norm2222.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2222.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2222 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2222_valid)
def norm2223 : NormCertificate := Strichartz.RadialFast30.norm2223.slow
theorem norm2223_valid : norm2223.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2223.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2223 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2223_valid)
def norm2224 : NormCertificate := Strichartz.RadialFast30.norm2224.slow
theorem norm2224_valid : norm2224.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2224.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2224 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2224_valid)
def norm2225 : NormCertificate := Strichartz.RadialFast30.norm2225.slow
theorem norm2225_valid : norm2225.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2225.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2225 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2225_valid)
def norm2226 : NormCertificate := Strichartz.RadialFast30.norm2226.slow
theorem norm2226_valid : norm2226.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2226.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2226 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2226_valid)
def norm2227 : NormCertificate := Strichartz.RadialFast30.norm2227.slow
theorem norm2227_valid : norm2227.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2227.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2227 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2227_valid)
def norm2228 : NormCertificate := Strichartz.RadialFast30.norm2228.slow
theorem norm2228_valid : norm2228.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2228.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2228 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2228_valid)
def norm2229 : NormCertificate := Strichartz.RadialFast30.norm2229.slow
theorem norm2229_valid : norm2229.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2229.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2229 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2229_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
