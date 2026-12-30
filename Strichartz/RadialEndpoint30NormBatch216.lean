module

public import Strichartz.RadialFast30Batch216
import all Strichartz.RadialFast30Batch216
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2160 : NormCertificate := Strichartz.RadialFast30.norm2160.slow
theorem norm2160_valid : norm2160.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2160.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2160 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2160_valid)
def norm2161 : NormCertificate := Strichartz.RadialFast30.norm2161.slow
theorem norm2161_valid : norm2161.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2161.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2161 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2161_valid)
def norm2162 : NormCertificate := Strichartz.RadialFast30.norm2162.slow
theorem norm2162_valid : norm2162.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2162.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2162 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2162_valid)
def norm2163 : NormCertificate := Strichartz.RadialFast30.norm2163.slow
theorem norm2163_valid : norm2163.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2163.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2163 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2163_valid)
def norm2164 : NormCertificate := Strichartz.RadialFast30.norm2164.slow
theorem norm2164_valid : norm2164.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2164.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2164 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2164_valid)
def norm2165 : NormCertificate := Strichartz.RadialFast30.norm2165.slow
theorem norm2165_valid : norm2165.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2165.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2165 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm2165_valid)
def norm2166 : NormCertificate := Strichartz.RadialFast30.norm2166.slow
theorem norm2166_valid : norm2166.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2166.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2166 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2166_valid)
def norm2167 : NormCertificate := Strichartz.RadialFast30.norm2167.slow
theorem norm2167_valid : norm2167.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2167.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2167 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2167_valid)
def norm2168 : NormCertificate := Strichartz.RadialFast30.norm2168.slow
theorem norm2168_valid : norm2168.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2168.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2168 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2168_valid)
def norm2169 : NormCertificate := Strichartz.RadialFast30.norm2169.slow
theorem norm2169_valid : norm2169.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2169.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2169 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2169_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
