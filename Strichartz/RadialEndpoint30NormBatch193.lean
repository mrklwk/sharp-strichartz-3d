module

public import Strichartz.RadialFast30Batch193
import all Strichartz.RadialFast30Batch193
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1930 : NormCertificate := Strichartz.RadialFast30.norm1930.slow
theorem norm1930_valid : norm1930.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1930.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1930 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1930_valid)
def norm1931 : NormCertificate := Strichartz.RadialFast30.norm1931.slow
theorem norm1931_valid : norm1931.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1931.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1931 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1931_valid)
def norm1932 : NormCertificate := Strichartz.RadialFast30.norm1932.slow
theorem norm1932_valid : norm1932.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1932.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1932 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1932_valid)
def norm1933 : NormCertificate := Strichartz.RadialFast30.norm1933.slow
theorem norm1933_valid : norm1933.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1933.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1933 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1933_valid)
def norm1934 : NormCertificate := Strichartz.RadialFast30.norm1934.slow
theorem norm1934_valid : norm1934.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1934.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1934 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1934_valid)
def norm1935 : NormCertificate := Strichartz.RadialFast30.norm1935.slow
theorem norm1935_valid : norm1935.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1935.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1935 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1935_valid)
def norm1936 : NormCertificate := Strichartz.RadialFast30.norm1936.slow
theorem norm1936_valid : norm1936.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1936.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1936 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm1936_valid)
def norm1937 : NormCertificate := Strichartz.RadialFast30.norm1937.slow
theorem norm1937_valid : norm1937.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1937.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1937 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1937_valid)
def norm1938 : NormCertificate := Strichartz.RadialFast30.norm1938.slow
theorem norm1938_valid : norm1938.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1938.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1938 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm1938_valid)
def norm1939 : NormCertificate := Strichartz.RadialFast30.norm1939.slow
theorem norm1939_valid : norm1939.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1939.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1939 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1939_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
