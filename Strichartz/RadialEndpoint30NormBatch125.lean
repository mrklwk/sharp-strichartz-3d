module

public import Strichartz.RadialFast30Batch125
import all Strichartz.RadialFast30Batch125
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1250 : NormCertificate := Strichartz.RadialFast30.norm1250.slow
theorem norm1250_valid : norm1250.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1250.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1250 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm1250_valid)
def norm1251 : NormCertificate := Strichartz.RadialFast30.norm1251.slow
theorem norm1251_valid : norm1251.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1251.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1251 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1251_valid)
def norm1252 : NormCertificate := Strichartz.RadialFast30.norm1252.slow
theorem norm1252_valid : norm1252.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1252.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1252 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1252_valid)
def norm1253 : NormCertificate := Strichartz.RadialFast30.norm1253.slow
theorem norm1253_valid : norm1253.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1253.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1253 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1253_valid)
def norm1254 : NormCertificate := Strichartz.RadialFast30.norm1254.slow
theorem norm1254_valid : norm1254.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1254.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1254 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1254_valid)
def norm1255 : NormCertificate := Strichartz.RadialFast30.norm1255.slow
theorem norm1255_valid : norm1255.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1255.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1255 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1255_valid)
def norm1256 : NormCertificate := Strichartz.RadialFast30.norm1256.slow
theorem norm1256_valid : norm1256.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1256.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1256 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1256_valid)
def norm1257 : NormCertificate := Strichartz.RadialFast30.norm1257.slow
theorem norm1257_valid : norm1257.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1257.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1257 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1257_valid)
def norm1258 : NormCertificate := Strichartz.RadialFast30.norm1258.slow
theorem norm1258_valid : norm1258.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1258.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1258 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1258_valid)
def norm1259 : NormCertificate := Strichartz.RadialFast30.norm1259.slow
theorem norm1259_valid : norm1259.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1259.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1259 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1259_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
