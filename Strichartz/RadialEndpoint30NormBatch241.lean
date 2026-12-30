module

public import Strichartz.RadialFast30Batch241
import all Strichartz.RadialFast30Batch241
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2410 : NormCertificate := Strichartz.RadialFast30.norm2410.slow
theorem norm2410_valid : norm2410.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2410.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2410 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2410_valid)
def norm2411 : NormCertificate := Strichartz.RadialFast30.norm2411.slow
theorem norm2411_valid : norm2411.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2411.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2411 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2411_valid)
def norm2412 : NormCertificate := Strichartz.RadialFast30.norm2412.slow
theorem norm2412_valid : norm2412.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2412.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2412 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2412_valid)
def norm2413 : NormCertificate := Strichartz.RadialFast30.norm2413.slow
theorem norm2413_valid : norm2413.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2413.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2413 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2413_valid)
def norm2414 : NormCertificate := Strichartz.RadialFast30.norm2414.slow
theorem norm2414_valid : norm2414.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2414.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2414 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2414_valid)
def norm2415 : NormCertificate := Strichartz.RadialFast30.norm2415.slow
theorem norm2415_valid : norm2415.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2415.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2415 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2415_valid)
def norm2416 : NormCertificate := Strichartz.RadialFast30.norm2416.slow
theorem norm2416_valid : norm2416.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2416.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2416 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2416_valid)
def norm2417 : NormCertificate := Strichartz.RadialFast30.norm2417.slow
theorem norm2417_valid : norm2417.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2417.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2417 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2417_valid)
def norm2418 : NormCertificate := Strichartz.RadialFast30.norm2418.slow
theorem norm2418_valid : norm2418.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2418.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2418 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2418_valid)
def norm2419 : NormCertificate := Strichartz.RadialFast30.norm2419.slow
theorem norm2419_valid : norm2419.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2419.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2419 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2419_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
