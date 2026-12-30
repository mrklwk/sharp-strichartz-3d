module

public import Strichartz.RadialFast30Batch080
import all Strichartz.RadialFast30Batch080
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0800 : NormCertificate := Strichartz.RadialFast30.norm0800.slow
theorem norm0800_valid : norm0800.Valid arc038 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0800.Valid a) fast_arc038)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0800 Strichartz.RadialFast30.arc038 Strichartz.RadialFast30.norm0800_valid)
def norm0801 : NormCertificate := Strichartz.RadialFast30.norm0801.slow
theorem norm0801_valid : norm0801.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0801.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0801 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm0801_valid)
def norm0802 : NormCertificate := Strichartz.RadialFast30.norm0802.slow
theorem norm0802_valid : norm0802.Valid arc041 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0802.Valid a) fast_arc041)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0802 Strichartz.RadialFast30.arc041 Strichartz.RadialFast30.norm0802_valid)
def norm0803 : NormCertificate := Strichartz.RadialFast30.norm0803.slow
theorem norm0803_valid : norm0803.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0803.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0803 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm0803_valid)
def norm0804 : NormCertificate := Strichartz.RadialFast30.norm0804.slow
theorem norm0804_valid : norm0804.Valid arc045 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0804.Valid a) fast_arc045)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0804 Strichartz.RadialFast30.arc045 Strichartz.RadialFast30.norm0804_valid)
def norm0805 : NormCertificate := Strichartz.RadialFast30.norm0805.slow
theorem norm0805_valid : norm0805.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0805.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0805 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm0805_valid)
def norm0806 : NormCertificate := Strichartz.RadialFast30.norm0806.slow
theorem norm0806_valid : norm0806.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0806.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0806 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm0806_valid)
def norm0807 : NormCertificate := Strichartz.RadialFast30.norm0807.slow
theorem norm0807_valid : norm0807.Valid arc051 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0807.Valid a) fast_arc051)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0807 Strichartz.RadialFast30.arc051 Strichartz.RadialFast30.norm0807_valid)
def norm0808 : NormCertificate := Strichartz.RadialFast30.norm0808.slow
theorem norm0808_valid : norm0808.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0808.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0808 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm0808_valid)
def norm0809 : NormCertificate := Strichartz.RadialFast30.norm0809.slow
theorem norm0809_valid : norm0809.Valid arc055 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0809.Valid a) fast_arc055)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0809 Strichartz.RadialFast30.arc055 Strichartz.RadialFast30.norm0809_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
