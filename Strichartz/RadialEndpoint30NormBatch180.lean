module

public import Strichartz.RadialFast30Batch180
import all Strichartz.RadialFast30Batch180
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1800 : NormCertificate := Strichartz.RadialFast30.norm1800.slow
theorem norm1800_valid : norm1800.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1800.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1800 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1800_valid)
def norm1801 : NormCertificate := Strichartz.RadialFast30.norm1801.slow
theorem norm1801_valid : norm1801.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1801.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1801 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1801_valid)
def norm1802 : NormCertificate := Strichartz.RadialFast30.norm1802.slow
theorem norm1802_valid : norm1802.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1802.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1802 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1802_valid)
def norm1803 : NormCertificate := Strichartz.RadialFast30.norm1803.slow
theorem norm1803_valid : norm1803.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1803.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1803 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1803_valid)
def norm1804 : NormCertificate := Strichartz.RadialFast30.norm1804.slow
theorem norm1804_valid : norm1804.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1804.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1804 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1804_valid)
def norm1805 : NormCertificate := Strichartz.RadialFast30.norm1805.slow
theorem norm1805_valid : norm1805.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1805.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1805 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1805_valid)
def norm1806 : NormCertificate := Strichartz.RadialFast30.norm1806.slow
theorem norm1806_valid : norm1806.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1806.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1806 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1806_valid)
def norm1807 : NormCertificate := Strichartz.RadialFast30.norm1807.slow
theorem norm1807_valid : norm1807.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1807.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1807 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1807_valid)
def norm1808 : NormCertificate := Strichartz.RadialFast30.norm1808.slow
theorem norm1808_valid : norm1808.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1808.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1808 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1808_valid)
def norm1809 : NormCertificate := Strichartz.RadialFast30.norm1809.slow
theorem norm1809_valid : norm1809.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1809.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1809 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1809_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
