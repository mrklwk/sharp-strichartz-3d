module

public import Strichartz.RadialFast30Batch189
import all Strichartz.RadialFast30Batch189
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1890 : NormCertificate := Strichartz.RadialFast30.norm1890.slow
theorem norm1890_valid : norm1890.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1890.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1890 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1890_valid)
def norm1891 : NormCertificate := Strichartz.RadialFast30.norm1891.slow
theorem norm1891_valid : norm1891.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1891.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1891 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1891_valid)
def norm1892 : NormCertificate := Strichartz.RadialFast30.norm1892.slow
theorem norm1892_valid : norm1892.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1892.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1892 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1892_valid)
def norm1893 : NormCertificate := Strichartz.RadialFast30.norm1893.slow
theorem norm1893_valid : norm1893.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1893.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1893 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1893_valid)
def norm1894 : NormCertificate := Strichartz.RadialFast30.norm1894.slow
theorem norm1894_valid : norm1894.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1894.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1894 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1894_valid)
def norm1895 : NormCertificate := Strichartz.RadialFast30.norm1895.slow
theorem norm1895_valid : norm1895.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1895.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1895 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1895_valid)
def norm1896 : NormCertificate := Strichartz.RadialFast30.norm1896.slow
theorem norm1896_valid : norm1896.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1896.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1896 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1896_valid)
def norm1897 : NormCertificate := Strichartz.RadialFast30.norm1897.slow
theorem norm1897_valid : norm1897.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1897.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1897 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1897_valid)
def norm1898 : NormCertificate := Strichartz.RadialFast30.norm1898.slow
theorem norm1898_valid : norm1898.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1898.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1898 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1898_valid)
def norm1899 : NormCertificate := Strichartz.RadialFast30.norm1899.slow
theorem norm1899_valid : norm1899.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1899.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1899 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1899_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
