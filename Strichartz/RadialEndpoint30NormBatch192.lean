module

public import Strichartz.RadialFast30Batch192
import all Strichartz.RadialFast30Batch192
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1920 : NormCertificate := Strichartz.RadialFast30.norm1920.slow
theorem norm1920_valid : norm1920.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1920.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1920 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1920_valid)
def norm1921 : NormCertificate := Strichartz.RadialFast30.norm1921.slow
theorem norm1921_valid : norm1921.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1921.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1921 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1921_valid)
def norm1922 : NormCertificate := Strichartz.RadialFast30.norm1922.slow
theorem norm1922_valid : norm1922.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1922.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1922 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1922_valid)
def norm1923 : NormCertificate := Strichartz.RadialFast30.norm1923.slow
theorem norm1923_valid : norm1923.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1923.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1923 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm1923_valid)
def norm1924 : NormCertificate := Strichartz.RadialFast30.norm1924.slow
theorem norm1924_valid : norm1924.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1924.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1924 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm1924_valid)
def norm1925 : NormCertificate := Strichartz.RadialFast30.norm1925.slow
theorem norm1925_valid : norm1925.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1925.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1925 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1925_valid)
def norm1926 : NormCertificate := Strichartz.RadialFast30.norm1926.slow
theorem norm1926_valid : norm1926.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1926.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1926 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1926_valid)
def norm1927 : NormCertificate := Strichartz.RadialFast30.norm1927.slow
theorem norm1927_valid : norm1927.Valid arc015 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1927.Valid a) fast_arc015)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1927 Strichartz.RadialFast30.arc015 Strichartz.RadialFast30.norm1927_valid)
def norm1928 : NormCertificate := Strichartz.RadialFast30.norm1928.slow
theorem norm1928_valid : norm1928.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1928.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1928 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1928_valid)
def norm1929 : NormCertificate := Strichartz.RadialFast30.norm1929.slow
theorem norm1929_valid : norm1929.Valid arc018 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1929.Valid a) fast_arc018)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1929 Strichartz.RadialFast30.arc018 Strichartz.RadialFast30.norm1929_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
