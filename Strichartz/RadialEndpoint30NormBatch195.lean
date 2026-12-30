module

public import Strichartz.RadialFast30Batch195
import all Strichartz.RadialFast30Batch195
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1950 : NormCertificate := Strichartz.RadialFast30.norm1950.slow
theorem norm1950_valid : norm1950.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1950.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1950 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1950_valid)
def norm1951 : NormCertificate := Strichartz.RadialFast30.norm1951.slow
theorem norm1951_valid : norm1951.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1951.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1951 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1951_valid)
def norm1952 : NormCertificate := Strichartz.RadialFast30.norm1952.slow
theorem norm1952_valid : norm1952.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1952.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1952 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1952_valid)
def norm1953 : NormCertificate := Strichartz.RadialFast30.norm1953.slow
theorem norm1953_valid : norm1953.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1953.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1953 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1953_valid)
def norm1954 : NormCertificate := Strichartz.RadialFast30.norm1954.slow
theorem norm1954_valid : norm1954.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1954.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1954 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1954_valid)
def norm1955 : NormCertificate := Strichartz.RadialFast30.norm1955.slow
theorem norm1955_valid : norm1955.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1955.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1955 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1955_valid)
def norm1956 : NormCertificate := Strichartz.RadialFast30.norm1956.slow
theorem norm1956_valid : norm1956.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1956.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1956 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1956_valid)
def norm1957 : NormCertificate := Strichartz.RadialFast30.norm1957.slow
theorem norm1957_valid : norm1957.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1957.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1957 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1957_valid)
def norm1958 : NormCertificate := Strichartz.RadialFast30.norm1958.slow
theorem norm1958_valid : norm1958.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1958.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1958 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1958_valid)
def norm1959 : NormCertificate := Strichartz.RadialFast30.norm1959.slow
theorem norm1959_valid : norm1959.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1959.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1959 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1959_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
