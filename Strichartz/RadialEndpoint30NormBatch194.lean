module

public import Strichartz.RadialFast30Batch194
import all Strichartz.RadialFast30Batch194
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm1940 : NormCertificate := Strichartz.RadialFast30.norm1940.slow
theorem norm1940_valid : norm1940.Valid arc033 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1940.Valid a) fast_arc033)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1940 Strichartz.RadialFast30.arc033 Strichartz.RadialFast30.norm1940_valid)
def norm1941 : NormCertificate := Strichartz.RadialFast30.norm1941.slow
theorem norm1941_valid : norm1941.Valid arc035 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1941.Valid a) fast_arc035)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1941 Strichartz.RadialFast30.arc035 Strichartz.RadialFast30.norm1941_valid)
def norm1942 : NormCertificate := Strichartz.RadialFast30.norm1942.slow
theorem norm1942_valid : norm1942.Valid arc037 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1942.Valid a) fast_arc037)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1942 Strichartz.RadialFast30.arc037 Strichartz.RadialFast30.norm1942_valid)
def norm1943 : NormCertificate := Strichartz.RadialFast30.norm1943.slow
theorem norm1943_valid : norm1943.Valid arc039 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1943.Valid a) fast_arc039)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1943 Strichartz.RadialFast30.arc039 Strichartz.RadialFast30.norm1943_valid)
def norm1944 : NormCertificate := Strichartz.RadialFast30.norm1944.slow
theorem norm1944_valid : norm1944.Valid arc043 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1944.Valid a) fast_arc043)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1944 Strichartz.RadialFast30.arc043 Strichartz.RadialFast30.norm1944_valid)
def norm1945 : NormCertificate := Strichartz.RadialFast30.norm1945.slow
theorem norm1945_valid : norm1945.Valid arc047 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1945.Valid a) fast_arc047)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1945 Strichartz.RadialFast30.arc047 Strichartz.RadialFast30.norm1945_valid)
def norm1946 : NormCertificate := Strichartz.RadialFast30.norm1946.slow
theorem norm1946_valid : norm1946.Valid arc049 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1946.Valid a) fast_arc049)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1946 Strichartz.RadialFast30.arc049 Strichartz.RadialFast30.norm1946_valid)
def norm1947 : NormCertificate := Strichartz.RadialFast30.norm1947.slow
theorem norm1947_valid : norm1947.Valid arc053 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1947.Valid a) fast_arc053)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1947 Strichartz.RadialFast30.arc053 Strichartz.RadialFast30.norm1947_valid)
def norm1948 : NormCertificate := Strichartz.RadialFast30.norm1948.slow
theorem norm1948_valid : norm1948.Valid arc059 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1948.Valid a) fast_arc059)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1948 Strichartz.RadialFast30.arc059 Strichartz.RadialFast30.norm1948_valid)
def norm1949 : NormCertificate := Strichartz.RadialFast30.norm1949.slow
theorem norm1949_valid : norm1949.Valid arc069 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm1949.Valid a) fast_arc069)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm1949 Strichartz.RadialFast30.arc069 Strichartz.RadialFast30.norm1949_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
