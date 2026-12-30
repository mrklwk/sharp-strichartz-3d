module

public import Strichartz.RadialFast30Batch176
import all Strichartz.RadialFast30Batch176
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1760 : NormCertificate := Strichartz.RadialFast30.norm1760.slow
theorem norm1760_valid : norm1760.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1760.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1760 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1760_valid)
def norm1761 : NormCertificate := Strichartz.RadialFast30.norm1761.slow
theorem norm1761_valid : norm1761.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1761.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1761 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1761_valid)
def norm1762 : NormCertificate := Strichartz.RadialFast30.norm1762.slow
theorem norm1762_valid : norm1762.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1762.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1762 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm1762_valid)
def norm1763 : NormCertificate := Strichartz.RadialFast30.norm1763.slow
theorem norm1763_valid : norm1763.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1763.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1763 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm1763_valid)
def norm1764 : NormCertificate := Strichartz.RadialFast30.norm1764.slow
theorem norm1764_valid : norm1764.Valid arc087 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1764.Valid a) fast_arc087)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1764 Strichartz.RadialFast30.arc087 Strichartz.RadialFast30.norm1764_valid)
def norm1765 : NormCertificate := Strichartz.RadialFast30.norm1765.slow
theorem norm1765_valid : norm1765.Valid arc091 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1765.Valid a) fast_arc091)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1765 Strichartz.RadialFast30.arc091 Strichartz.RadialFast30.norm1765_valid)
def norm1766 : NormCertificate := Strichartz.RadialFast30.norm1766.slow
theorem norm1766_valid : norm1766.Valid arc095 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1766.Valid a) fast_arc095)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1766 Strichartz.RadialFast30.arc095 Strichartz.RadialFast30.norm1766_valid)
def norm1767 : NormCertificate := Strichartz.RadialFast30.norm1767.slow
theorem norm1767_valid : norm1767.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1767.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1767 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1767_valid)
def norm1768 : NormCertificate := Strichartz.RadialFast30.norm1768.slow
theorem norm1768_valid : norm1768.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1768.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1768 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1768_valid)
def norm1769 : NormCertificate := Strichartz.RadialFast30.norm1769.slow
theorem norm1769_valid : norm1769.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1769.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1769 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1769_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
