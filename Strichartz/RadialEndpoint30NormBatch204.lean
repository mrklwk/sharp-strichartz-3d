module

public import Strichartz.RadialFast30Batch204
import all Strichartz.RadialFast30Batch204
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2040 : NormCertificate := Strichartz.RadialFast30.norm2040.slow
theorem norm2040_valid : norm2040.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2040.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2040 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm2040_valid)
def norm2041 : NormCertificate := Strichartz.RadialFast30.norm2041.slow
theorem norm2041_valid : norm2041.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2041.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2041 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm2041_valid)
def norm2042 : NormCertificate := Strichartz.RadialFast30.norm2042.slow
theorem norm2042_valid : norm2042.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2042.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2042 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2042_valid)
def norm2043 : NormCertificate := Strichartz.RadialFast30.norm2043.slow
theorem norm2043_valid : norm2043.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2043.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2043 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2043_valid)
def norm2044 : NormCertificate := Strichartz.RadialFast30.norm2044.slow
theorem norm2044_valid : norm2044.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2044.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2044 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2044_valid)
def norm2045 : NormCertificate := Strichartz.RadialFast30.norm2045.slow
theorem norm2045_valid : norm2045.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2045.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2045 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2045_valid)
def norm2046 : NormCertificate := Strichartz.RadialFast30.norm2046.slow
theorem norm2046_valid : norm2046.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2046.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2046 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2046_valid)
def norm2047 : NormCertificate := Strichartz.RadialFast30.norm2047.slow
theorem norm2047_valid : norm2047.Valid arc007 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2047.Valid a) fast_arc007)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2047 Strichartz.RadialFast30.arc007 Strichartz.RadialFast30.norm2047_valid)
def norm2048 : NormCertificate := Strichartz.RadialFast30.norm2048.slow
theorem norm2048_valid : norm2048.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2048.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2048 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2048_valid)
def norm2049 : NormCertificate := Strichartz.RadialFast30.norm2049.slow
theorem norm2049_valid : norm2049.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2049.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2049 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2049_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
