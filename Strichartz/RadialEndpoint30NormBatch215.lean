module

public import Strichartz.RadialFast30Batch215
import all Strichartz.RadialFast30Batch215
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2150 : NormCertificate := Strichartz.RadialFast30.norm2150.slow
theorem norm2150_valid : norm2150.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2150.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2150 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm2150_valid)
def norm2151 : NormCertificate := Strichartz.RadialFast30.norm2151.slow
theorem norm2151_valid : norm2151.Valid arc024 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2151.Valid a) fast_arc024)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2151 Strichartz.RadialFast30.arc024 Strichartz.RadialFast30.norm2151_valid)
def norm2152 : NormCertificate := Strichartz.RadialFast30.norm2152.slow
theorem norm2152_valid : norm2152.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2152.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2152 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm2152_valid)
def norm2153 : NormCertificate := Strichartz.RadialFast30.norm2153.slow
theorem norm2153_valid : norm2153.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2153.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2153 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm2153_valid)
def norm2154 : NormCertificate := Strichartz.RadialFast30.norm2154.slow
theorem norm2154_valid : norm2154.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2154.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2154 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm2154_valid)
def norm2155 : NormCertificate := Strichartz.RadialFast30.norm2155.slow
theorem norm2155_valid : norm2155.Valid arc029 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2155.Valid a) fast_arc029)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2155 Strichartz.RadialFast30.arc029 Strichartz.RadialFast30.norm2155_valid)
def norm2156 : NormCertificate := Strichartz.RadialFast30.norm2156.slow
theorem norm2156_valid : norm2156.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2156.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2156 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm2156_valid)
def norm2157 : NormCertificate := Strichartz.RadialFast30.norm2157.slow
theorem norm2157_valid : norm2157.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2157.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2157 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm2157_valid)
def norm2158 : NormCertificate := Strichartz.RadialFast30.norm2158.slow
theorem norm2158_valid : norm2158.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2158.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2158 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm2158_valid)
def norm2159 : NormCertificate := Strichartz.RadialFast30.norm2159.slow
theorem norm2159_valid : norm2159.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2159.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2159 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2159_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
