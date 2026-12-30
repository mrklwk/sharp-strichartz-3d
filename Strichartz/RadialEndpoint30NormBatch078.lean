module

public import Strichartz.RadialFast30Batch078
import all Strichartz.RadialFast30Batch078
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0780 : NormCertificate := Strichartz.RadialFast30.norm0780.slow
theorem norm0780_valid : norm0780.Valid arc106 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0780.Valid a) fast_arc106)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0780 Strichartz.RadialFast30.arc106 Strichartz.RadialFast30.norm0780_valid)
def norm0781 : NormCertificate := Strichartz.RadialFast30.norm0781.slow
theorem norm0781_valid : norm0781.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0781.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0781 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm0781_valid)
def norm0782 : NormCertificate := Strichartz.RadialFast30.norm0782.slow
theorem norm0782_valid : norm0782.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0782.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0782 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm0782_valid)
def norm0783 : NormCertificate := Strichartz.RadialFast30.norm0783.slow
theorem norm0783_valid : norm0783.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0783.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0783 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0783_valid)
def norm0784 : NormCertificate := Strichartz.RadialFast30.norm0784.slow
theorem norm0784_valid : norm0784.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0784.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0784 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0784_valid)
def norm0785 : NormCertificate := Strichartz.RadialFast30.norm0785.slow
theorem norm0785_valid : norm0785.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0785.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0785 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0785_valid)
def norm0786 : NormCertificate := Strichartz.RadialFast30.norm0786.slow
theorem norm0786_valid : norm0786.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0786.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0786 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0786_valid)
def norm0787 : NormCertificate := Strichartz.RadialFast30.norm0787.slow
theorem norm0787_valid : norm0787.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0787.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0787 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0787_valid)
def norm0788 : NormCertificate := Strichartz.RadialFast30.norm0788.slow
theorem norm0788_valid : norm0788.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0788.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0788 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm0788_valid)
def norm0789 : NormCertificate := Strichartz.RadialFast30.norm0789.slow
theorem norm0789_valid : norm0789.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0789.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0789 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm0789_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
