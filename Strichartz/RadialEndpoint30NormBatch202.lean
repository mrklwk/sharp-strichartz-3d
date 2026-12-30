module

public import Strichartz.RadialFast30Batch202
import all Strichartz.RadialFast30Batch202
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2020 : NormCertificate := Strichartz.RadialFast30.norm2020.slow
theorem norm2020_valid : norm2020.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2020.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2020 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2020_valid)
def norm2021 : NormCertificate := Strichartz.RadialFast30.norm2021.slow
theorem norm2021_valid : norm2021.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2021.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2021 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2021_valid)
def norm2022 : NormCertificate := Strichartz.RadialFast30.norm2022.slow
theorem norm2022_valid : norm2022.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2022.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2022 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2022_valid)
def norm2023 : NormCertificate := Strichartz.RadialFast30.norm2023.slow
theorem norm2023_valid : norm2023.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2023.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2023 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm2023_valid)
def norm2024 : NormCertificate := Strichartz.RadialFast30.norm2024.slow
theorem norm2024_valid : norm2024.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2024.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2024 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2024_valid)
def norm2025 : NormCertificate := Strichartz.RadialFast30.norm2025.slow
theorem norm2025_valid : norm2025.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2025.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2025 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm2025_valid)
def norm2026 : NormCertificate := Strichartz.RadialFast30.norm2026.slow
theorem norm2026_valid : norm2026.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2026.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2026 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2026_valid)
def norm2027 : NormCertificate := Strichartz.RadialFast30.norm2027.slow
theorem norm2027_valid : norm2027.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2027.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2027 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2027_valid)
def norm2028 : NormCertificate := Strichartz.RadialFast30.norm2028.slow
theorem norm2028_valid : norm2028.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2028.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2028 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2028_valid)
def norm2029 : NormCertificate := Strichartz.RadialFast30.norm2029.slow
theorem norm2029_valid : norm2029.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2029.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2029 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2029_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
