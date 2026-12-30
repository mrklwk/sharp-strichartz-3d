module

public import Strichartz.RadialFast30Batch203
import all Strichartz.RadialFast30Batch203
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2030 : NormCertificate := Strichartz.RadialFast30.norm2030.slow
theorem norm2030_valid : norm2030.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2030.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2030 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm2030_valid)
def norm2031 : NormCertificate := Strichartz.RadialFast30.norm2031.slow
theorem norm2031_valid : norm2031.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2031.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2031 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2031_valid)
def norm2032 : NormCertificate := Strichartz.RadialFast30.norm2032.slow
theorem norm2032_valid : norm2032.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2032.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2032 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm2032_valid)
def norm2033 : NormCertificate := Strichartz.RadialFast30.norm2033.slow
theorem norm2033_valid : norm2033.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2033.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2033 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2033_valid)
def norm2034 : NormCertificate := Strichartz.RadialFast30.norm2034.slow
theorem norm2034_valid : norm2034.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2034.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2034 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm2034_valid)
def norm2035 : NormCertificate := Strichartz.RadialFast30.norm2035.slow
theorem norm2035_valid : norm2035.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2035.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2035 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm2035_valid)
def norm2036 : NormCertificate := Strichartz.RadialFast30.norm2036.slow
theorem norm2036_valid : norm2036.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2036.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2036 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm2036_valid)
def norm2037 : NormCertificate := Strichartz.RadialFast30.norm2037.slow
theorem norm2037_valid : norm2037.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2037.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2037 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm2037_valid)
def norm2038 : NormCertificate := Strichartz.RadialFast30.norm2038.slow
theorem norm2038_valid : norm2038.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2038.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2038 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm2038_valid)
def norm2039 : NormCertificate := Strichartz.RadialFast30.norm2039.slow
theorem norm2039_valid : norm2039.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2039.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2039 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm2039_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
