module

public import Strichartz.RadialFast30Batch101
import all Strichartz.RadialFast30Batch101
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1010 : NormCertificate := Strichartz.RadialFast30.norm1010.slow
theorem norm1010_valid : norm1010.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1010.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1010 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1010_valid)
def norm1011 : NormCertificate := Strichartz.RadialFast30.norm1011.slow
theorem norm1011_valid : norm1011.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1011.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1011 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm1011_valid)
def norm1012 : NormCertificate := Strichartz.RadialFast30.norm1012.slow
theorem norm1012_valid : norm1012.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1012.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1012 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1012_valid)
def norm1013 : NormCertificate := Strichartz.RadialFast30.norm1013.slow
theorem norm1013_valid : norm1013.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1013.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1013 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm1013_valid)
def norm1014 : NormCertificate := Strichartz.RadialFast30.norm1014.slow
theorem norm1014_valid : norm1014.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1014.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1014 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1014_valid)
def norm1015 : NormCertificate := Strichartz.RadialFast30.norm1015.slow
theorem norm1015_valid : norm1015.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1015.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1015 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm1015_valid)
def norm1016 : NormCertificate := Strichartz.RadialFast30.norm1016.slow
theorem norm1016_valid : norm1016.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1016.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1016 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1016_valid)
def norm1017 : NormCertificate := Strichartz.RadialFast30.norm1017.slow
theorem norm1017_valid : norm1017.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1017.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1017 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm1017_valid)
def norm1018 : NormCertificate := Strichartz.RadialFast30.norm1018.slow
theorem norm1018_valid : norm1018.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1018.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1018 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1018_valid)
def norm1019 : NormCertificate := Strichartz.RadialFast30.norm1019.slow
theorem norm1019_valid : norm1019.Valid arc048 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1019.Valid a) fast_arc048)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1019 Strichartz.RadialFast30.arc048 Strichartz.RadialFast30.norm1019_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
