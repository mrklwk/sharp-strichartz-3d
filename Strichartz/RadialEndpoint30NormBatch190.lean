module

public import Strichartz.RadialFast30Batch190
import all Strichartz.RadialFast30Batch190
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1900 : NormCertificate := Strichartz.RadialFast30.norm1900.slow
theorem norm1900_valid : norm1900.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1900.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1900 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1900_valid)
def norm1901 : NormCertificate := Strichartz.RadialFast30.norm1901.slow
theorem norm1901_valid : norm1901.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1901.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1901 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1901_valid)
def norm1902 : NormCertificate := Strichartz.RadialFast30.norm1902.slow
theorem norm1902_valid : norm1902.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1902.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1902 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1902_valid)
def norm1903 : NormCertificate := Strichartz.RadialFast30.norm1903.slow
theorem norm1903_valid : norm1903.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1903.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1903 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1903_valid)
def norm1904 : NormCertificate := Strichartz.RadialFast30.norm1904.slow
theorem norm1904_valid : norm1904.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1904.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1904 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1904_valid)
def norm1905 : NormCertificate := Strichartz.RadialFast30.norm1905.slow
theorem norm1905_valid : norm1905.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1905.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1905 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1905_valid)
def norm1906 : NormCertificate := Strichartz.RadialFast30.norm1906.slow
theorem norm1906_valid : norm1906.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1906.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1906 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1906_valid)
def norm1907 : NormCertificate := Strichartz.RadialFast30.norm1907.slow
theorem norm1907_valid : norm1907.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1907.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1907 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1907_valid)
def norm1908 : NormCertificate := Strichartz.RadialFast30.norm1908.slow
theorem norm1908_valid : norm1908.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1908.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1908 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1908_valid)
def norm1909 : NormCertificate := Strichartz.RadialFast30.norm1909.slow
theorem norm1909_valid : norm1909.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1909.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1909 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1909_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
