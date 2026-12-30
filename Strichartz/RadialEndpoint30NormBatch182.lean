module

public import Strichartz.RadialFast30Batch182
import all Strichartz.RadialFast30Batch182
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1820 : NormCertificate := Strichartz.RadialFast30.norm1820.slow
theorem norm1820_valid : norm1820.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1820.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1820 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm1820_valid)
def norm1821 : NormCertificate := Strichartz.RadialFast30.norm1821.slow
theorem norm1821_valid : norm1821.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1821.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1821 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1821_valid)
def norm1822 : NormCertificate := Strichartz.RadialFast30.norm1822.slow
theorem norm1822_valid : norm1822.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1822.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1822 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1822_valid)
def norm1823 : NormCertificate := Strichartz.RadialFast30.norm1823.slow
theorem norm1823_valid : norm1823.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1823.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1823 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1823_valid)
def norm1824 : NormCertificate := Strichartz.RadialFast30.norm1824.slow
theorem norm1824_valid : norm1824.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1824.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1824 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1824_valid)
def norm1825 : NormCertificate := Strichartz.RadialFast30.norm1825.slow
theorem norm1825_valid : norm1825.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1825.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1825 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1825_valid)
def norm1826 : NormCertificate := Strichartz.RadialFast30.norm1826.slow
theorem norm1826_valid : norm1826.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1826.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1826 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1826_valid)
def norm1827 : NormCertificate := Strichartz.RadialFast30.norm1827.slow
theorem norm1827_valid : norm1827.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1827.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1827 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1827_valid)
def norm1828 : NormCertificate := Strichartz.RadialFast30.norm1828.slow
theorem norm1828_valid : norm1828.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1828.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1828 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1828_valid)
def norm1829 : NormCertificate := Strichartz.RadialFast30.norm1829.slow
theorem norm1829_valid : norm1829.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1829.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1829 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1829_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
