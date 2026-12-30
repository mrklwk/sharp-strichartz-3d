module

public import Strichartz.RadialFast30Batch207
import all Strichartz.RadialFast30Batch207
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2070 : NormCertificate := Strichartz.RadialFast30.norm2070.slow
theorem norm2070_valid : norm2070.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2070.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2070 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm2070_valid)
def norm2071 : NormCertificate := Strichartz.RadialFast30.norm2071.slow
theorem norm2071_valid : norm2071.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2071.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2071 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm2071_valid)
def norm2072 : NormCertificate := Strichartz.RadialFast30.norm2072.slow
theorem norm2072_valid : norm2072.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2072.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2072 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm2072_valid)
def norm2073 : NormCertificate := Strichartz.RadialFast30.norm2073.slow
theorem norm2073_valid : norm2073.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2073.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2073 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm2073_valid)
def norm2074 : NormCertificate := Strichartz.RadialFast30.norm2074.slow
theorem norm2074_valid : norm2074.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2074.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2074 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm2074_valid)
def norm2075 : NormCertificate := Strichartz.RadialFast30.norm2075.slow
theorem norm2075_valid : norm2075.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2075.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2075 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm2075_valid)
def norm2076 : NormCertificate := Strichartz.RadialFast30.norm2076.slow
theorem norm2076_valid : norm2076.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2076.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2076 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm2076_valid)
def norm2077 : NormCertificate := Strichartz.RadialFast30.norm2077.slow
theorem norm2077_valid : norm2077.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2077.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2077 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm2077_valid)
def norm2078 : NormCertificate := Strichartz.RadialFast30.norm2078.slow
theorem norm2078_valid : norm2078.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2078.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2078 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm2078_valid)
def norm2079 : NormCertificate := Strichartz.RadialFast30.norm2079.slow
theorem norm2079_valid : norm2079.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2079.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2079 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm2079_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
