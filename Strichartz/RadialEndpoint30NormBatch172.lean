module

public import Strichartz.RadialFast30Batch172
import all Strichartz.RadialFast30Batch172
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1720 : NormCertificate := Strichartz.RadialFast30.norm1720.slow
theorem norm1720_valid : norm1720.Valid arc031 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1720.Valid a) fast_arc031)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1720 Strichartz.RadialFast30.arc031 Strichartz.RadialFast30.norm1720_valid)
def norm1721 : NormCertificate := Strichartz.RadialFast30.norm1721.slow
theorem norm1721_valid : norm1721.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1721.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1721 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1721_valid)
def norm1722 : NormCertificate := Strichartz.RadialFast30.norm1722.slow
theorem norm1722_valid : norm1722.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1722.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1722 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1722_valid)
def norm1723 : NormCertificate := Strichartz.RadialFast30.norm1723.slow
theorem norm1723_valid : norm1723.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1723.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1723 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1723_valid)
def norm1724 : NormCertificate := Strichartz.RadialFast30.norm1724.slow
theorem norm1724_valid : norm1724.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1724.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1724 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1724_valid)
def norm1725 : NormCertificate := Strichartz.RadialFast30.norm1725.slow
theorem norm1725_valid : norm1725.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1725.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1725 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1725_valid)
def norm1726 : NormCertificate := Strichartz.RadialFast30.norm1726.slow
theorem norm1726_valid : norm1726.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1726.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1726 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1726_valid)
def norm1727 : NormCertificate := Strichartz.RadialFast30.norm1727.slow
theorem norm1727_valid : norm1727.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1727.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1727 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1727_valid)
def norm1728 : NormCertificate := Strichartz.RadialFast30.norm1728.slow
theorem norm1728_valid : norm1728.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1728.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1728 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1728_valid)
def norm1729 : NormCertificate := Strichartz.RadialFast30.norm1729.slow
theorem norm1729_valid : norm1729.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1729.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1729 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1729_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
