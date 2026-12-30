module

public import Strichartz.RadialFast30Batch200
import all Strichartz.RadialFast30Batch200
public import Strichartz.RadialFast30ArcBridge
import all Strichartz.RadialFast30ArcBridge

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30
set_option maxHeartbeats 0
set_option Elab.async false
def norm2000 : NormCertificate := Strichartz.RadialFast30.norm2000.slow
theorem norm2000_valid : norm2000.Valid arc107 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2000.Valid a) fast_arc107)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2000 Strichartz.RadialFast30.arc107 Strichartz.RadialFast30.norm2000_valid)
def norm2001 : NormCertificate := Strichartz.RadialFast30.norm2001.slow
theorem norm2001_valid : norm2001.Valid arc000 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2001.Valid a) fast_arc000)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2001 Strichartz.RadialFast30.arc000 Strichartz.RadialFast30.norm2001_valid)
def norm2002 : NormCertificate := Strichartz.RadialFast30.norm2002.slow
theorem norm2002_valid : norm2002.Valid arc004 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2002.Valid a) fast_arc004)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2002 Strichartz.RadialFast30.arc004 Strichartz.RadialFast30.norm2002_valid)
def norm2003 : NormCertificate := Strichartz.RadialFast30.norm2003.slow
theorem norm2003_valid : norm2003.Valid arc005 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2003.Valid a) fast_arc005)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2003 Strichartz.RadialFast30.arc005 Strichartz.RadialFast30.norm2003_valid)
def norm2004 : NormCertificate := Strichartz.RadialFast30.norm2004.slow
theorem norm2004_valid : norm2004.Valid arc006 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2004.Valid a) fast_arc006)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2004 Strichartz.RadialFast30.arc006 Strichartz.RadialFast30.norm2004_valid)
def norm2005 : NormCertificate := Strichartz.RadialFast30.norm2005.slow
theorem norm2005_valid : norm2005.Valid arc009 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2005.Valid a) fast_arc009)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2005 Strichartz.RadialFast30.arc009 Strichartz.RadialFast30.norm2005_valid)
def norm2006 : NormCertificate := Strichartz.RadialFast30.norm2006.slow
theorem norm2006_valid : norm2006.Valid arc010 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2006.Valid a) fast_arc010)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2006 Strichartz.RadialFast30.arc010 Strichartz.RadialFast30.norm2006_valid)
def norm2007 : NormCertificate := Strichartz.RadialFast30.norm2007.slow
theorem norm2007_valid : norm2007.Valid arc012 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2007.Valid a) fast_arc012)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2007 Strichartz.RadialFast30.arc012 Strichartz.RadialFast30.norm2007_valid)
def norm2008 : NormCertificate := Strichartz.RadialFast30.norm2008.slow
theorem norm2008_valid : norm2008.Valid arc013 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2008.Valid a) fast_arc013)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2008 Strichartz.RadialFast30.arc013 Strichartz.RadialFast30.norm2008_valid)
def norm2009 : NormCertificate := Strichartz.RadialFast30.norm2009.slow
theorem norm2009_valid : norm2009.Valid arc014 :=
  Eq.mp (congrArg (fun a : ArcCertificate => norm2009.Valid a) fast_arc014)
    (Strichartz.RadialFast30.NormCertificate.valid_slow
      Strichartz.RadialFast30.norm2009 Strichartz.RadialFast30.arc014 Strichartz.RadialFast30.norm2009_valid)
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
