module

public import Strichartz.RadialFast30Batch094
import all Strichartz.RadialFast30Batch094
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm0940 : NormCertificate := Strichartz.RadialFast30.norm0940.slow
theorem norm0940_valid : norm0940.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0940.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0940 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm0940_valid)
def norm0941 : NormCertificate := Strichartz.RadialFast30.norm0941.slow
theorem norm0941_valid : norm0941.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0941.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0941 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm0941_valid)
def norm0942 : NormCertificate := Strichartz.RadialFast30.norm0942.slow
theorem norm0942_valid : norm0942.Valid arc017 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0942.Valid a) fast_arc017)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0942 Strichartz.RadialFast30.arc017 Strichartz.RadialFast30.norm0942_valid)
def norm0943 : NormCertificate := Strichartz.RadialFast30.norm0943.slow
theorem norm0943_valid : norm0943.Valid arc019 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0943.Valid a) fast_arc019)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0943 Strichartz.RadialFast30.arc019 Strichartz.RadialFast30.norm0943_valid)
def norm0944 : NormCertificate := Strichartz.RadialFast30.norm0944.slow
theorem norm0944_valid : norm0944.Valid arc020 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0944.Valid a) fast_arc020)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0944 Strichartz.RadialFast30.arc020 Strichartz.RadialFast30.norm0944_valid)
def norm0945 : NormCertificate := Strichartz.RadialFast30.norm0945.slow
theorem norm0945_valid : norm0945.Valid arc021 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0945.Valid a) fast_arc021)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0945 Strichartz.RadialFast30.arc021 Strichartz.RadialFast30.norm0945_valid)
def norm0946 : NormCertificate := Strichartz.RadialFast30.norm0946.slow
theorem norm0946_valid : norm0946.Valid arc022 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0946.Valid a) fast_arc022)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0946 Strichartz.RadialFast30.arc022 Strichartz.RadialFast30.norm0946_valid)
def norm0947 : NormCertificate := Strichartz.RadialFast30.norm0947.slow
theorem norm0947_valid : norm0947.Valid arc023 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0947.Valid a) fast_arc023)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0947 Strichartz.RadialFast30.arc023 Strichartz.RadialFast30.norm0947_valid)
def norm0948 : NormCertificate := Strichartz.RadialFast30.norm0948.slow
theorem norm0948_valid : norm0948.Valid arc025 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0948.Valid a) fast_arc025)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0948 Strichartz.RadialFast30.arc025 Strichartz.RadialFast30.norm0948_valid)
def norm0949 : NormCertificate := Strichartz.RadialFast30.norm0949.slow
theorem norm0949_valid : norm0949.Valid arc026 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm0949.Valid a) fast_arc026)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm0949 Strichartz.RadialFast30.arc026 Strichartz.RadialFast30.norm0949_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
