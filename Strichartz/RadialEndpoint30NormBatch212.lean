module

public import Strichartz.RadialFast30Batch212
import all Strichartz.RadialFast30Batch212
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2120 : NormCertificate := Strichartz.RadialFast30.norm2120.slow
theorem norm2120_valid : norm2120.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2120.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2120 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2120_valid)
def norm2121 : NormCertificate := Strichartz.RadialFast30.norm2121.slow
theorem norm2121_valid : norm2121.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2121.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2121 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm2121_valid)
def norm2122 : NormCertificate := Strichartz.RadialFast30.norm2122.slow
theorem norm2122_valid : norm2122.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2122.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2122 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2122_valid)
def norm2123 : NormCertificate := Strichartz.RadialFast30.norm2123.slow
theorem norm2123_valid : norm2123.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2123.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2123 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm2123_valid)
def norm2124 : NormCertificate := Strichartz.RadialFast30.norm2124.slow
theorem norm2124_valid : norm2124.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2124.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2124 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2124_valid)
def norm2125 : NormCertificate := Strichartz.RadialFast30.norm2125.slow
theorem norm2125_valid : norm2125.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2125.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2125 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2125_valid)
def norm2126 : NormCertificate := Strichartz.RadialFast30.norm2126.slow
theorem norm2126_valid : norm2126.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2126.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2126 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2126_valid)
def norm2127 : NormCertificate := Strichartz.RadialFast30.norm2127.slow
theorem norm2127_valid : norm2127.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2127.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2127 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2127_valid)
def norm2128 : NormCertificate := Strichartz.RadialFast30.norm2128.slow
theorem norm2128_valid : norm2128.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2128.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2128 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm2128_valid)
def norm2129 : NormCertificate := Strichartz.RadialFast30.norm2129.slow
theorem norm2129_valid : norm2129.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2129.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2129 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2129_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
