module

public import Strichartz.RadialFast30Batch210
import all Strichartz.RadialFast30Batch210
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2100 : NormCertificate := Strichartz.RadialFast30.norm2100.slow
theorem norm2100_valid : norm2100.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2100.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2100 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm2100_valid)
def norm2101 : NormCertificate := Strichartz.RadialFast30.norm2101.slow
theorem norm2101_valid : norm2101.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2101.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2101 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm2101_valid)
def norm2102 : NormCertificate := Strichartz.RadialFast30.norm2102.slow
theorem norm2102_valid : norm2102.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2102.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2102 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm2102_valid)
def norm2103 : NormCertificate := Strichartz.RadialFast30.norm2103.slow
theorem norm2103_valid : norm2103.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2103.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2103 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm2103_valid)
def norm2104 : NormCertificate := Strichartz.RadialFast30.norm2104.slow
theorem norm2104_valid : norm2104.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2104.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2104 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm2104_valid)
def norm2105 : NormCertificate := Strichartz.RadialFast30.norm2105.slow
theorem norm2105_valid : norm2105.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2105.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2105 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm2105_valid)
def norm2106 : NormCertificate := Strichartz.RadialFast30.norm2106.slow
theorem norm2106_valid : norm2106.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2106.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2106 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2106_valid)
def norm2107 : NormCertificate := Strichartz.RadialFast30.norm2107.slow
theorem norm2107_valid : norm2107.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2107.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2107 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm2107_valid)
def norm2108 : NormCertificate := Strichartz.RadialFast30.norm2108.slow
theorem norm2108_valid : norm2108.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2108.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2108 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2108_valid)
def norm2109 : NormCertificate := Strichartz.RadialFast30.norm2109.slow
theorem norm2109_valid : norm2109.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2109.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2109 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2109_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
