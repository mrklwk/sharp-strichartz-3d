module

public import Strichartz.RadialFast30Batch168
import all Strichartz.RadialFast30Batch168
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1680 : NormCertificate := Strichartz.RadialFast30.norm1680.slow
theorem norm1680_valid : norm1680.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1680.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1680 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm1680_valid)
def norm1681 : NormCertificate := Strichartz.RadialFast30.norm1681.slow
theorem norm1681_valid : norm1681.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1681.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1681 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm1681_valid)
def norm1682 : NormCertificate := Strichartz.RadialFast30.norm1682.slow
theorem norm1682_valid : norm1682.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1682.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1682 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm1682_valid)
def norm1683 : NormCertificate := Strichartz.RadialFast30.norm1683.slow
theorem norm1683_valid : norm1683.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1683.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1683 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm1683_valid)
def norm1684 : NormCertificate := Strichartz.RadialFast30.norm1684.slow
theorem norm1684_valid : norm1684.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1684.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1684 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm1684_valid)
def norm1685 : NormCertificate := Strichartz.RadialFast30.norm1685.slow
theorem norm1685_valid : norm1685.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1685.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1685 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm1685_valid)
def norm1686 : NormCertificate := Strichartz.RadialFast30.norm1686.slow
theorem norm1686_valid : norm1686.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1686.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1686 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm1686_valid)
def norm1687 : NormCertificate := Strichartz.RadialFast30.norm1687.slow
theorem norm1687_valid : norm1687.Valid arc027 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1687.Valid a) fast_arc027)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1687 Strichartz.RadialFast30.arc027 Strichartz.RadialFast30.norm1687_valid)
def norm1688 : NormCertificate := Strichartz.RadialFast30.norm1688.slow
theorem norm1688_valid : norm1688.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1688.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1688 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1688_valid)
def norm1689 : NormCertificate := Strichartz.RadialFast30.norm1689.slow
theorem norm1689_valid : norm1689.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1689.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1689 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1689_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
