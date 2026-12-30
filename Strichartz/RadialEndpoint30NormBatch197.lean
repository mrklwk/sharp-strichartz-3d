module

public import Strichartz.RadialFast30Batch197
import all Strichartz.RadialFast30Batch197
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1970 : NormCertificate := Strichartz.RadialFast30.norm1970.slow
theorem norm1970_valid : norm1970.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1970.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1970 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1970_valid)
def norm1971 : NormCertificate := Strichartz.RadialFast30.norm1971.slow
theorem norm1971_valid : norm1971.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1971.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1971 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1971_valid)
def norm1972 : NormCertificate := Strichartz.RadialFast30.norm1972.slow
theorem norm1972_valid : norm1972.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1972.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1972 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1972_valid)
def norm1973 : NormCertificate := Strichartz.RadialFast30.norm1973.slow
theorem norm1973_valid : norm1973.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1973.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1973 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1973_valid)
def norm1974 : NormCertificate := Strichartz.RadialFast30.norm1974.slow
theorem norm1974_valid : norm1974.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1974.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1974 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1974_valid)
def norm1975 : NormCertificate := Strichartz.RadialFast30.norm1975.slow
theorem norm1975_valid : norm1975.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1975.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1975 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1975_valid)
def norm1976 : NormCertificate := Strichartz.RadialFast30.norm1976.slow
theorem norm1976_valid : norm1976.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1976.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1976 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1976_valid)
def norm1977 : NormCertificate := Strichartz.RadialFast30.norm1977.slow
theorem norm1977_valid : norm1977.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1977.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1977 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1977_valid)
def norm1978 : NormCertificate := Strichartz.RadialFast30.norm1978.slow
theorem norm1978_valid : norm1978.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1978.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1978 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1978_valid)
def norm1979 : NormCertificate := Strichartz.RadialFast30.norm1979.slow
theorem norm1979_valid : norm1979.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1979.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1979 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1979_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
