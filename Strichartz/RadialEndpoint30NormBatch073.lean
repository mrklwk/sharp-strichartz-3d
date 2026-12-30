module

public import Strichartz.RadialFast30Batch073
import all Strichartz.RadialFast30Batch073
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0730 : NormCertificate := Strichartz.RadialFast30.norm0730.slow
theorem norm0730_valid : norm0730.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0730.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0730 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm0730_valid)
def norm0731 : NormCertificate := Strichartz.RadialFast30.norm0731.slow
theorem norm0731_valid : norm0731.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0731.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0731 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0731_valid)
def norm0732 : NormCertificate := Strichartz.RadialFast30.norm0732.slow
theorem norm0732_valid : norm0732.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0732.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0732 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0732_valid)
def norm0733 : NormCertificate := Strichartz.RadialFast30.norm0733.slow
theorem norm0733_valid : norm0733.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0733.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0733 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0733_valid)
def norm0734 : NormCertificate := Strichartz.RadialFast30.norm0734.slow
theorem norm0734_valid : norm0734.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0734.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0734 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0734_valid)
def norm0735 : NormCertificate := Strichartz.RadialFast30.norm0735.slow
theorem norm0735_valid : norm0735.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0735.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0735 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm0735_valid)
def norm0736 : NormCertificate := Strichartz.RadialFast30.norm0736.slow
theorem norm0736_valid : norm0736.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0736.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0736 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm0736_valid)
def norm0737 : NormCertificate := Strichartz.RadialFast30.norm0737.slow
theorem norm0737_valid : norm0737.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0737.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0737 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm0737_valid)
def norm0738 : NormCertificate := Strichartz.RadialFast30.norm0738.slow
theorem norm0738_valid : norm0738.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0738.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0738 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm0738_valid)
def norm0739 : NormCertificate := Strichartz.RadialFast30.norm0739.slow
theorem norm0739_valid : norm0739.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0739.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0739 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm0739_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
