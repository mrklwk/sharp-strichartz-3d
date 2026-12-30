module

public import Strichartz.RadialFast30Batch081
import all Strichartz.RadialFast30Batch081
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0810 : NormCertificate := Strichartz.RadialFast30.norm0810.slow
theorem norm0810_valid : norm0810.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0810.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0810 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm0810_valid)
def norm0811 : NormCertificate := Strichartz.RadialFast30.norm0811.slow
theorem norm0811_valid : norm0811.Valid arc063 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0811.Valid a) fast_arc063)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0811 Strichartz.RadialFast30.arc063 Strichartz.RadialFast30.norm0811_valid)
def norm0812 : NormCertificate := Strichartz.RadialFast30.norm0812.slow
theorem norm0812_valid : norm0812.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0812.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0812 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm0812_valid)
def norm0813 : NormCertificate := Strichartz.RadialFast30.norm0813.slow
theorem norm0813_valid : norm0813.Valid arc073 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0813.Valid a) fast_arc073)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0813 Strichartz.RadialFast30.arc073 Strichartz.RadialFast30.norm0813_valid)
def norm0814 : NormCertificate := Strichartz.RadialFast30.norm0814.slow
theorem norm0814_valid : norm0814.Valid arc075 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0814.Valid a) fast_arc075)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0814 Strichartz.RadialFast30.arc075 Strichartz.RadialFast30.norm0814_valid)
def norm0815 : NormCertificate := Strichartz.RadialFast30.norm0815.slow
theorem norm0815_valid : norm0815.Valid arc078 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0815.Valid a) fast_arc078)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0815 Strichartz.RadialFast30.arc078 Strichartz.RadialFast30.norm0815_valid)
def norm0816 : NormCertificate := Strichartz.RadialFast30.norm0816.slow
theorem norm0816_valid : norm0816.Valid arc080 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0816.Valid a) fast_arc080)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0816 Strichartz.RadialFast30.arc080 Strichartz.RadialFast30.norm0816_valid)
def norm0817 : NormCertificate := Strichartz.RadialFast30.norm0817.slow
theorem norm0817_valid : norm0817.Valid arc082 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0817.Valid a) fast_arc082)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0817 Strichartz.RadialFast30.arc082 Strichartz.RadialFast30.norm0817_valid)
def norm0818 : NormCertificate := Strichartz.RadialFast30.norm0818.slow
theorem norm0818_valid : norm0818.Valid arc084 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0818.Valid a) fast_arc084)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0818 Strichartz.RadialFast30.arc084 Strichartz.RadialFast30.norm0818_valid)
def norm0819 : NormCertificate := Strichartz.RadialFast30.norm0819.slow
theorem norm0819_valid : norm0819.Valid arc085 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0819.Valid a) fast_arc085)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0819 Strichartz.RadialFast30.arc085 Strichartz.RadialFast30.norm0819_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
