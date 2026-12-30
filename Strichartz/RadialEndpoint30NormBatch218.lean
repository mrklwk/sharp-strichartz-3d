module

public import Strichartz.RadialFast30Batch218
import all Strichartz.RadialFast30Batch218
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2180 : NormCertificate := Strichartz.RadialFast30.norm2180.slow
theorem norm2180_valid : norm2180.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2180.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2180 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2180_valid)
def norm2181 : NormCertificate := Strichartz.RadialFast30.norm2181.slow
theorem norm2181_valid : norm2181.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2181.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2181 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2181_valid)
def norm2182 : NormCertificate := Strichartz.RadialFast30.norm2182.slow
theorem norm2182_valid : norm2182.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2182.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2182 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2182_valid)
def norm2183 : NormCertificate := Strichartz.RadialFast30.norm2183.slow
theorem norm2183_valid : norm2183.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2183.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2183 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2183_valid)
def norm2184 : NormCertificate := Strichartz.RadialFast30.norm2184.slow
theorem norm2184_valid : norm2184.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2184.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2184 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2184_valid)
def norm2185 : NormCertificate := Strichartz.RadialFast30.norm2185.slow
theorem norm2185_valid : norm2185.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2185.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2185 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2185_valid)
def norm2186 : NormCertificate := Strichartz.RadialFast30.norm2186.slow
theorem norm2186_valid : norm2186.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2186.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2186 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2186_valid)
def norm2187 : NormCertificate := Strichartz.RadialFast30.norm2187.slow
theorem norm2187_valid : norm2187.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2187.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2187 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2187_valid)
def norm2188 : NormCertificate := Strichartz.RadialFast30.norm2188.slow
theorem norm2188_valid : norm2188.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2188.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2188 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2188_valid)
def norm2189 : NormCertificate := Strichartz.RadialFast30.norm2189.slow
theorem norm2189_valid : norm2189.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2189.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2189 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2189_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
