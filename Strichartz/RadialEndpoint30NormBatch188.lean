module

public import Strichartz.RadialFast30Batch188
import all Strichartz.RadialFast30Batch188
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1880 : NormCertificate := Strichartz.RadialFast30.norm1880.slow
theorem norm1880_valid : norm1880.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1880.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1880 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1880_valid)
def norm1881 : NormCertificate := Strichartz.RadialFast30.norm1881.slow
theorem norm1881_valid : norm1881.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1881.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1881 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1881_valid)
def norm1882 : NormCertificate := Strichartz.RadialFast30.norm1882.slow
theorem norm1882_valid : norm1882.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1882.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1882 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1882_valid)
def norm1883 : NormCertificate := Strichartz.RadialFast30.norm1883.slow
theorem norm1883_valid : norm1883.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1883.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1883 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1883_valid)
def norm1884 : NormCertificate := Strichartz.RadialFast30.norm1884.slow
theorem norm1884_valid : norm1884.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1884.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1884 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm1884_valid)
def norm1885 : NormCertificate := Strichartz.RadialFast30.norm1885.slow
theorem norm1885_valid : norm1885.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1885.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1885 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1885_valid)
def norm1886 : NormCertificate := Strichartz.RadialFast30.norm1886.slow
theorem norm1886_valid : norm1886.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1886.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1886 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1886_valid)
def norm1887 : NormCertificate := Strichartz.RadialFast30.norm1887.slow
theorem norm1887_valid : norm1887.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1887.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1887 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1887_valid)
def norm1888 : NormCertificate := Strichartz.RadialFast30.norm1888.slow
theorem norm1888_valid : norm1888.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1888.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1888 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1888_valid)
def norm1889 : NormCertificate := Strichartz.RadialFast30.norm1889.slow
theorem norm1889_valid : norm1889.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1889.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1889 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1889_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
