module

public import Strichartz.RadialFast30Batch170
import all Strichartz.RadialFast30Batch170
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1700 : NormCertificate := Strichartz.RadialFast30.norm1700.slow
theorem norm1700_valid : norm1700.Valid arc100 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1700.Valid a) fast_arc100)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1700 Strichartz.RadialFast30.arc100 Strichartz.RadialFast30.norm1700_valid)
def norm1701 : NormCertificate := Strichartz.RadialFast30.norm1701.slow
theorem norm1701_valid : norm1701.Valid arc102 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1701.Valid a) fast_arc102)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1701 Strichartz.RadialFast30.arc102 Strichartz.RadialFast30.norm1701_valid)
def norm1702 : NormCertificate := Strichartz.RadialFast30.norm1702.slow
theorem norm1702_valid : norm1702.Valid arc105 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1702.Valid a) fast_arc105)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1702 Strichartz.RadialFast30.arc105 Strichartz.RadialFast30.norm1702_valid)
def norm1703 : NormCertificate := Strichartz.RadialFast30.norm1703.slow
theorem norm1703_valid : norm1703.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1703.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1703 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm1703_valid)
def norm1704 : NormCertificate := Strichartz.RadialFast30.norm1704.slow
theorem norm1704_valid : norm1704.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1704.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1704 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm1704_valid)
def norm1705 : NormCertificate := Strichartz.RadialFast30.norm1705.slow
theorem norm1705_valid : norm1705.Valid arc002 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1705.Valid a) fast_arc002)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1705 Strichartz.RadialFast30.arc002 Strichartz.RadialFast30.norm1705_valid)
def norm1706 : NormCertificate := Strichartz.RadialFast30.norm1706.slow
theorem norm1706_valid : norm1706.Valid arc003 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1706.Valid a) fast_arc003)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1706 Strichartz.RadialFast30.arc003 Strichartz.RadialFast30.norm1706_valid)
def norm1707 : NormCertificate := Strichartz.RadialFast30.norm1707.slow
theorem norm1707_valid : norm1707.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1707.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1707 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm1707_valid)
def norm1708 : NormCertificate := Strichartz.RadialFast30.norm1708.slow
theorem norm1708_valid : norm1708.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1708.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1708 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm1708_valid)
def norm1709 : NormCertificate := Strichartz.RadialFast30.norm1709.slow
theorem norm1709_valid : norm1709.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1709.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1709 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm1709_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
