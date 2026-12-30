module

public import Strichartz.RadialFast30Batch178
import all Strichartz.RadialFast30Batch178
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1780 : NormCertificate := Strichartz.RadialFast30.norm1780.slow
theorem norm1780_valid : norm1780.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1780.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1780 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1780_valid)
def norm1781 : NormCertificate := Strichartz.RadialFast30.norm1781.slow
theorem norm1781_valid : norm1781.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1781.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1781 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1781_valid)
def norm1782 : NormCertificate := Strichartz.RadialFast30.norm1782.slow
theorem norm1782_valid : norm1782.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1782.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1782 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1782_valid)
def norm1783 : NormCertificate := Strichartz.RadialFast30.norm1783.slow
theorem norm1783_valid : norm1783.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1783.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1783 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1783_valid)
def norm1784 : NormCertificate := Strichartz.RadialFast30.norm1784.slow
theorem norm1784_valid : norm1784.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1784.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1784 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1784_valid)
def norm1785 : NormCertificate := Strichartz.RadialFast30.norm1785.slow
theorem norm1785_valid : norm1785.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1785.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1785 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1785_valid)
def norm1786 : NormCertificate := Strichartz.RadialFast30.norm1786.slow
theorem norm1786_valid : norm1786.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1786.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1786 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1786_valid)
def norm1787 : NormCertificate := Strichartz.RadialFast30.norm1787.slow
theorem norm1787_valid : norm1787.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1787.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1787 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1787_valid)
def norm1788 : NormCertificate := Strichartz.RadialFast30.norm1788.slow
theorem norm1788_valid : norm1788.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1788.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1788 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1788_valid)
def norm1789 : NormCertificate := Strichartz.RadialFast30.norm1789.slow
theorem norm1789_valid : norm1789.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1789.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1789 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1789_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
