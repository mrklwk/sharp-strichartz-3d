module

public import Strichartz.RadialFast30Batch175
import all Strichartz.RadialFast30Batch175
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1750 : NormCertificate := Strichartz.RadialFast30.norm1750.slow
theorem norm1750_valid : norm1750.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1750.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1750 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1750_valid)
def norm1751 : NormCertificate := Strichartz.RadialFast30.norm1751.slow
theorem norm1751_valid : norm1751.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1751.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1751 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1751_valid)
def norm1752 : NormCertificate := Strichartz.RadialFast30.norm1752.slow
theorem norm1752_valid : norm1752.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1752.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1752 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1752_valid)
def norm1753 : NormCertificate := Strichartz.RadialFast30.norm1753.slow
theorem norm1753_valid : norm1753.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1753.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1753 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1753_valid)
def norm1754 : NormCertificate := Strichartz.RadialFast30.norm1754.slow
theorem norm1754_valid : norm1754.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1754.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1754 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1754_valid)
def norm1755 : NormCertificate := Strichartz.RadialFast30.norm1755.slow
theorem norm1755_valid : norm1755.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1755.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1755 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1755_valid)
def norm1756 : NormCertificate := Strichartz.RadialFast30.norm1756.slow
theorem norm1756_valid : norm1756.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1756.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1756 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1756_valid)
def norm1757 : NormCertificate := Strichartz.RadialFast30.norm1757.slow
theorem norm1757_valid : norm1757.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1757.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1757 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1757_valid)
def norm1758 : NormCertificate := Strichartz.RadialFast30.norm1758.slow
theorem norm1758_valid : norm1758.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1758.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1758 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1758_valid)
def norm1759 : NormCertificate := Strichartz.RadialFast30.norm1759.slow
theorem norm1759_valid : norm1759.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1759.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1759 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1759_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
