module

public import Strichartz.RadialFast30Batch184
import all Strichartz.RadialFast30Batch184
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1840 : NormCertificate := Strichartz.RadialFast30.norm1840.slow
theorem norm1840_valid : norm1840.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1840.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1840 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1840_valid)
def norm1841 : NormCertificate := Strichartz.RadialFast30.norm1841.slow
theorem norm1841_valid : norm1841.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1841.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1841 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1841_valid)
def norm1842 : NormCertificate := Strichartz.RadialFast30.norm1842.slow
theorem norm1842_valid : norm1842.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1842.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1842 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1842_valid)
def norm1843 : NormCertificate := Strichartz.RadialFast30.norm1843.slow
theorem norm1843_valid : norm1843.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1843.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1843 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1843_valid)
def norm1844 : NormCertificate := Strichartz.RadialFast30.norm1844.slow
theorem norm1844_valid : norm1844.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1844.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1844 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1844_valid)
def norm1845 : NormCertificate := Strichartz.RadialFast30.norm1845.slow
theorem norm1845_valid : norm1845.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1845.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1845 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1845_valid)
def norm1846 : NormCertificate := Strichartz.RadialFast30.norm1846.slow
theorem norm1846_valid : norm1846.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1846.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1846 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm1846_valid)
def norm1847 : NormCertificate := Strichartz.RadialFast30.norm1847.slow
theorem norm1847_valid : norm1847.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1847.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1847 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1847_valid)
def norm1848 : NormCertificate := Strichartz.RadialFast30.norm1848.slow
theorem norm1848_valid : norm1848.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1848.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1848 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1848_valid)
def norm1849 : NormCertificate := Strichartz.RadialFast30.norm1849.slow
theorem norm1849_valid : norm1849.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1849.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1849 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1849_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
