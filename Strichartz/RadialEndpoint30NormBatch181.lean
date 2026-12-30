module

public import Strichartz.RadialFast30Batch181
import all Strichartz.RadialFast30Batch181
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1810 : NormCertificate := Strichartz.RadialFast30.norm1810.slow
theorem norm1810_valid : norm1810.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1810.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1810 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1810_valid)
def norm1811 : NormCertificate := Strichartz.RadialFast30.norm1811.slow
theorem norm1811_valid : norm1811.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1811.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1811 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1811_valid)
def norm1812 : NormCertificate := Strichartz.RadialFast30.norm1812.slow
theorem norm1812_valid : norm1812.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1812.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1812 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm1812_valid)
def norm1813 : NormCertificate := Strichartz.RadialFast30.norm1813.slow
theorem norm1813_valid : norm1813.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1813.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1813 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1813_valid)
def norm1814 : NormCertificate := Strichartz.RadialFast30.norm1814.slow
theorem norm1814_valid : norm1814.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1814.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1814 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1814_valid)
def norm1815 : NormCertificate := Strichartz.RadialFast30.norm1815.slow
theorem norm1815_valid : norm1815.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1815.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1815 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1815_valid)
def norm1816 : NormCertificate := Strichartz.RadialFast30.norm1816.slow
theorem norm1816_valid : norm1816.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1816.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1816 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1816_valid)
def norm1817 : NormCertificate := Strichartz.RadialFast30.norm1817.slow
theorem norm1817_valid : norm1817.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1817.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1817 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1817_valid)
def norm1818 : NormCertificate := Strichartz.RadialFast30.norm1818.slow
theorem norm1818_valid : norm1818.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1818.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1818 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm1818_valid)
def norm1819 : NormCertificate := Strichartz.RadialFast30.norm1819.slow
theorem norm1819_valid : norm1819.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1819.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1819 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1819_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
