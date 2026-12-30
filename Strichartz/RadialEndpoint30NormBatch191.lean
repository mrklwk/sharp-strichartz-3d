module

public import Strichartz.RadialFast30Batch191
import all Strichartz.RadialFast30Batch191
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1910 : NormCertificate := Strichartz.RadialFast30.norm1910.slow
theorem norm1910_valid : norm1910.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1910.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1910 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1910_valid)
def norm1911 : NormCertificate := Strichartz.RadialFast30.norm1911.slow
theorem norm1911_valid : norm1911.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1911.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1911 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm1911_valid)
def norm1912 : NormCertificate := Strichartz.RadialFast30.norm1912.slow
theorem norm1912_valid : norm1912.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1912.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1912 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1912_valid)
def norm1913 : NormCertificate := Strichartz.RadialFast30.norm1913.slow
theorem norm1913_valid : norm1913.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1913.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1913 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1913_valid)
def norm1914 : NormCertificate := Strichartz.RadialFast30.norm1914.slow
theorem norm1914_valid : norm1914.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1914.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1914 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1914_valid)
def norm1915 : NormCertificate := Strichartz.RadialFast30.norm1915.slow
theorem norm1915_valid : norm1915.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1915.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1915 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1915_valid)
def norm1916 : NormCertificate := Strichartz.RadialFast30.norm1916.slow
theorem norm1916_valid : norm1916.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1916.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1916 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1916_valid)
def norm1917 : NormCertificate := Strichartz.RadialFast30.norm1917.slow
theorem norm1917_valid : norm1917.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1917.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1917 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1917_valid)
def norm1918 : NormCertificate := Strichartz.RadialFast30.norm1918.slow
theorem norm1918_valid : norm1918.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1918.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1918 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1918_valid)
def norm1919 : NormCertificate := Strichartz.RadialFast30.norm1919.slow
theorem norm1919_valid : norm1919.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1919.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1919 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1919_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
