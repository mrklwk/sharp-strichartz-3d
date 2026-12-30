module

public import Strichartz.RadialFast30Batch140
import all Strichartz.RadialFast30Batch140
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1400 : NormCertificate := Strichartz.RadialFast30.norm1400.slow
theorem norm1400_valid : norm1400.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1400.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1400 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1400_valid)
def norm1401 : NormCertificate := Strichartz.RadialFast30.norm1401.slow
theorem norm1401_valid : norm1401.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1401.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1401 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1401_valid)
def norm1402 : NormCertificate := Strichartz.RadialFast30.norm1402.slow
theorem norm1402_valid : norm1402.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1402.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1402 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1402_valid)
def norm1403 : NormCertificate := Strichartz.RadialFast30.norm1403.slow
theorem norm1403_valid : norm1403.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1403.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1403 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1403_valid)
def norm1404 : NormCertificate := Strichartz.RadialFast30.norm1404.slow
theorem norm1404_valid : norm1404.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1404.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1404 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1404_valid)
def norm1405 : NormCertificate := Strichartz.RadialFast30.norm1405.slow
theorem norm1405_valid : norm1405.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1405.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1405 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1405_valid)
def norm1406 : NormCertificate := Strichartz.RadialFast30.norm1406.slow
theorem norm1406_valid : norm1406.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1406.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1406 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1406_valid)
def norm1407 : NormCertificate := Strichartz.RadialFast30.norm1407.slow
theorem norm1407_valid : norm1407.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1407.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1407 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1407_valid)
def norm1408 : NormCertificate := Strichartz.RadialFast30.norm1408.slow
theorem norm1408_valid : norm1408.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1408.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1408 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1408_valid)
def norm1409 : NormCertificate := Strichartz.RadialFast30.norm1409.slow
theorem norm1409_valid : norm1409.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1409.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1409 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1409_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
