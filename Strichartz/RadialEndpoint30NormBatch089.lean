module

public import Strichartz.RadialFast30Batch089
import all Strichartz.RadialFast30Batch089
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0890 : NormCertificate := Strichartz.RadialFast30.norm0890.slow
theorem norm0890_valid : norm0890.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0890.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0890 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0890_valid)
def norm0891 : NormCertificate := Strichartz.RadialFast30.norm0891.slow
theorem norm0891_valid : norm0891.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0891.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0891 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0891_valid)
def norm0892 : NormCertificate := Strichartz.RadialFast30.norm0892.slow
theorem norm0892_valid : norm0892.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0892.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0892 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm0892_valid)
def norm0893 : NormCertificate := Strichartz.RadialFast30.norm0893.slow
theorem norm0893_valid : norm0893.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0893.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0893 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm0893_valid)
def norm0894 : NormCertificate := Strichartz.RadialFast30.norm0894.slow
theorem norm0894_valid : norm0894.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0894.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0894 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm0894_valid)
def norm0895 : NormCertificate := Strichartz.RadialFast30.norm0895.slow
theorem norm0895_valid : norm0895.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0895.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0895 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm0895_valid)
def norm0896 : NormCertificate := Strichartz.RadialFast30.norm0896.slow
theorem norm0896_valid : norm0896.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0896.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0896 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm0896_valid)
def norm0897 : NormCertificate := Strichartz.RadialFast30.norm0897.slow
theorem norm0897_valid : norm0897.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0897.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0897 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm0897_valid)
def norm0898 : NormCertificate := Strichartz.RadialFast30.norm0898.slow
theorem norm0898_valid : norm0898.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0898.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0898 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm0898_valid)
def norm0899 : NormCertificate := Strichartz.RadialFast30.norm0899.slow
theorem norm0899_valid : norm0899.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0899.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0899 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm0899_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
