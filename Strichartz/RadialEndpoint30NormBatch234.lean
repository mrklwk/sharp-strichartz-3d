module

public import Strichartz.RadialFast30Batch234
import all Strichartz.RadialFast30Batch234
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2340 : NormCertificate := Strichartz.RadialFast30.norm2340.slow
theorem norm2340_valid : norm2340.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2340.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2340 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm2340_valid)
def norm2341 : NormCertificate := Strichartz.RadialFast30.norm2341.slow
theorem norm2341_valid : norm2341.Valid arc016 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2341.Valid a) fast_arc016)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2341 Strichartz.RadialFast30.arc016 Strichartz.RadialFast30.norm2341_valid)
def norm2342 : NormCertificate := Strichartz.RadialFast30.norm2342.slow
theorem norm2342_valid : norm2342.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2342.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2342 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2342_valid)
def norm2343 : NormCertificate := Strichartz.RadialFast30.norm2343.slow
theorem norm2343_valid : norm2343.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2343.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2343 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2343_valid)
def norm2344 : NormCertificate := Strichartz.RadialFast30.norm2344.slow
theorem norm2344_valid : norm2344.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2344.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2344 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2344_valid)
def norm2345 : NormCertificate := Strichartz.RadialFast30.norm2345.slow
theorem norm2345_valid : norm2345.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2345.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2345 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2345_valid)
def norm2346 : NormCertificate := Strichartz.RadialFast30.norm2346.slow
theorem norm2346_valid : norm2346.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2346.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2346 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2346_valid)
def norm2347 : NormCertificate := Strichartz.RadialFast30.norm2347.slow
theorem norm2347_valid : norm2347.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2347.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2347 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2347_valid)
def norm2348 : NormCertificate := Strichartz.RadialFast30.norm2348.slow
theorem norm2348_valid : norm2348.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2348.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2348 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2348_valid)
def norm2349 : NormCertificate := Strichartz.RadialFast30.norm2349.slow
theorem norm2349_valid : norm2349.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2349.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2349 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2349_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
