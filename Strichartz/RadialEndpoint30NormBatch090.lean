module

public import Strichartz.RadialFast30Batch090
import all Strichartz.RadialFast30Batch090
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0900 : NormCertificate := Strichartz.RadialFast30.norm0900.slow
theorem norm0900_valid : norm0900.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0900.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0900 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm0900_valid)
def norm0901 : NormCertificate := Strichartz.RadialFast30.norm0901.slow
theorem norm0901_valid : norm0901.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0901.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0901 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm0901_valid)
def norm0902 : NormCertificate := Strichartz.RadialFast30.norm0902.slow
theorem norm0902_valid : norm0902.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0902.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0902 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm0902_valid)
def norm0903 : NormCertificate := Strichartz.RadialFast30.norm0903.slow
theorem norm0903_valid : norm0903.Valid arc036 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0903.Valid a) fast_arc036)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0903 Strichartz.RadialFast30.arc036 Strichartz.RadialFast30.norm0903_valid)
def norm0904 : NormCertificate := Strichartz.RadialFast30.norm0904.slow
theorem norm0904_valid : norm0904.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0904.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0904 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm0904_valid)
def norm0905 : NormCertificate := Strichartz.RadialFast30.norm0905.slow
theorem norm0905_valid : norm0905.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0905.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0905 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm0905_valid)
def norm0906 : NormCertificate := Strichartz.RadialFast30.norm0906.slow
theorem norm0906_valid : norm0906.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0906.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0906 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm0906_valid)
def norm0907 : NormCertificate := Strichartz.RadialFast30.norm0907.slow
theorem norm0907_valid : norm0907.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0907.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0907 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm0907_valid)
def norm0908 : NormCertificate := Strichartz.RadialFast30.norm0908.slow
theorem norm0908_valid : norm0908.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0908.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0908 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm0908_valid)
def norm0909 : NormCertificate := Strichartz.RadialFast30.norm0909.slow
theorem norm0909_valid : norm0909.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0909.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0909 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm0909_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
