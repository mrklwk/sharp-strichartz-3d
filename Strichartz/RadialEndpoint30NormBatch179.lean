module

public import Strichartz.RadialFast30Batch179
import all Strichartz.RadialFast30Batch179
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1790 : NormCertificate := Strichartz.RadialFast30.norm1790.slow
theorem norm1790_valid : norm1790.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1790.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1790 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1790_valid)
def norm1791 : NormCertificate := Strichartz.RadialFast30.norm1791.slow
theorem norm1791_valid : norm1791.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1791.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1791 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1791_valid)
def norm1792 : NormCertificate := Strichartz.RadialFast30.norm1792.slow
theorem norm1792_valid : norm1792.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1792.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1792 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1792_valid)
def norm1793 : NormCertificate := Strichartz.RadialFast30.norm1793.slow
theorem norm1793_valid : norm1793.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1793.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1793 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1793_valid)
def norm1794 : NormCertificate := Strichartz.RadialFast30.norm1794.slow
theorem norm1794_valid : norm1794.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1794.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1794 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1794_valid)
def norm1795 : NormCertificate := Strichartz.RadialFast30.norm1795.slow
theorem norm1795_valid : norm1795.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1795.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1795 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1795_valid)
def norm1796 : NormCertificate := Strichartz.RadialFast30.norm1796.slow
theorem norm1796_valid : norm1796.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1796.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1796 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1796_valid)
def norm1797 : NormCertificate := Strichartz.RadialFast30.norm1797.slow
theorem norm1797_valid : norm1797.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1797.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1797 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1797_valid)
def norm1798 : NormCertificate := Strichartz.RadialFast30.norm1798.slow
theorem norm1798_valid : norm1798.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1798.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1798 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1798_valid)
def norm1799 : NormCertificate := Strichartz.RadialFast30.norm1799.slow
theorem norm1799_valid : norm1799.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1799.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1799 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1799_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
