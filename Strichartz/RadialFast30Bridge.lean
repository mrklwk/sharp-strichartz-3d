module

public import Strichartz.RadialFast30Core
import all Strichartz.RadialFast30Core
public import Strichartz.RadialEndpoint30NormCert
import all Strichartz.RadialEndpoint30NormCert

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The lightweight rational evaluator proves exactly the numeric
proposition consumed by the physical radial construction. -/
namespace Strichartz.RadialFast30
open Free.Stability.SixProbe

def Interval.slow (a : Interval) : RadialEndpoint30.Interval := ⟨a.lo,a.hi⟩
@[simp] theorem slow_point (q : ℚ) : (Interval.point q).slow=RadialEndpoint30.Interval.point q := rfl
@[simp] theorem slow_add (a b : Interval) : (a.add b).slow=a.slow.add b.slow := rfl
@[simp] theorem slow_neg (a : Interval) : a.neg.slow=a.slow.neg := rfl
@[simp] theorem slow_sub (a b : Interval) : (a.sub b).slow=a.slow.sub b.slow := rfl
@[simp] theorem slow_mul (a b : Interval) : (a.mul b).slow=a.slow.mul b.slow := rfl
@[simp] theorem slow_inv (a : Interval) : a.inv.slow=a.slow.inv := rfl
@[simp] theorem slow_div (a b : Interval) : (a.div b).slow=a.slow.div b.slow := rfl
@[simp] theorem slow_pi : Interval.pi.slow=RadialEndpoint30.Interval.pi := rfl
@[simp] theorem slow_nonnegPow (a : Interval) (n : ℕ) :
    (a.nonnegPow n).slow=a.slow.nonnegPow n := rfl
@[simp] theorem slow_pow (a : Interval) (n : ℕ) : (a.pow n).slow=a.slow.pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Interval.pow,RadialEndpoint30.Interval.pow,slow_mul,ih]
@[simp] theorem slow_sum (f : ℕ → Interval) (n : ℕ) :
    (Interval.sum f n).slow=RadialEndpoint30.Interval.sum (fun n => (f n).slow) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Interval.sum,RadialEndpoint30.Interval.sum,slow_add,ih]

def ArcCertificate.slow (a : ArcCertificate) : RadialEndpoint30.ArcCertificate :=
  ⟨a.x,a.massBound.slow,a.coeff.map Interval.slow⟩
@[simp] theorem slow_read (a : ArcCertificate) (n : ℕ) : (a.read n).slow=a.slow.read n := by
  simp [ArcCertificate.read,ArcCertificate.slow,RadialEndpoint30.ArcCertificate.read,
    Interval.slow,Interval.point,RadialEndpoint30.Interval.point]
  cases h : a.coeff[n]? <;> simp [h,Interval.slow]

def RootBox.slow (b : RootBox) : RadialEndpoint30.RootBox :=
  ⟨b.z.slow,b.root.slow,b.fourth.slow,b.edge.slow⟩
@[simp] theorem slow_root_valid (b : RootBox) : b.slow.Valid↔b.Valid := Iff.rfl

@[simp] theorem slow_correctionI (v W Z : Interval) (k : ℚ) (n : ℕ) :
    (correctionI v W Z k n).slow=RadialEndpoint30.correctionI v.slow W.slow Z.slow k n := by
  simp only [correctionI,RadialEndpoint30.correctionI,slow_add,slow_mul,slow_point,slow_pow,slow_nonnegPow]
@[simp] theorem slow_remainderI (r z k U : ℚ) :
    (remainderI r z k U).slow=RadialEndpoint30.remainderI r z k U := by
  simp only [remainderI,RadialEndpoint30.remainderI,slow_add,slow_div,slow_point,slow_pow,slow_pi]
@[simp] theorem slow_planeV (a : ArcCertificate) (A : ℚ) (n : ℕ) :
    (planeV a A n).slow=RadialEndpoint30.planeV a.slow A n := by
  simp only [planeV,RadialEndpoint30.planeV,slow_mul,slow_point,slow_read]
@[simp] theorem slow_lineV (a : ArcCertificate) (A c₃ c₄ : ℚ) (n : ℕ) :
    (lineV a A c₃ c₄ n).slow=RadialEndpoint30.lineV a.slow A c₃ c₄ n := by
  simp only [lineV,RadialEndpoint30.lineV,slow_mul,slow_point,slow_read]
@[simp] theorem slow_planeFiniteI (a : ArcCertificate) (A k : ℚ) (W Z : Interval) :
    (planeFiniteI a A k W Z).slow=RadialEndpoint30.planeFiniteI a.slow A k W.slow Z.slow := by
  simp only [planeFiniteI,RadialEndpoint30.planeFiniteI,slow_sum,slow_correctionI,slow_planeV]
@[simp] theorem binomialQ_eq (n : ℕ) : binomialQ n=RadialEndpoint30.binomialQ n := by
  simp only [binomialQ,RadialEndpoint30.binomialQ,Nat.fast_choose,Nat.choose_eq_descFactorial_div_factorial]
@[simp] theorem slow_lineFiniteI (a : ArcCertificate) (A c₃ c₄ k : ℚ) (W Z : Interval) :
    (lineFiniteI a A c₃ c₄ k W Z).slow=RadialEndpoint30.lineFiniteI a.slow A c₃ c₄ k W.slow Z.slow := by
  simp only [lineFiniteI,RadialEndpoint30.lineFiniteI,slow_sum,slow_mul,slow_point,
    slow_correctionI,slow_lineV,binomialQ_eq]
@[simp] theorem slow_planeBound (a : ArcCertificate) (A k : ℚ) (b : RootBox) :
    (planeBound a A k b).slow=RadialEndpoint30.planeBound a.slow A k b.slow := by
  simp only [planeBound,RadialEndpoint30.planeBound,slow_add,slow_point,slow_planeFiniteI,slow_remainderI]
  rfl
@[simp] theorem slow_linePureI (k : ℚ) (b : RootBox) :
    (linePureI k b).slow=RadialEndpoint30.linePureI k b.slow := by
  simp only [linePureI,RadialEndpoint30.linePureI,slow_mul,slow_point,slow_sub]
  rfl
@[simp] theorem slow_lineBound (a : ArcCertificate) (A c₃ c₄ k : ℚ) (b : RootBox) :
    (lineBound a A c₃ c₄ k b).slow=RadialEndpoint30.lineBound a.slow A c₃ c₄ k b.slow := by
  simp only [lineBound,RadialEndpoint30.lineBound,slow_add,slow_linePureI,slow_lineFiniteI,slow_remainderI]
  rfl
@[simp] theorem slow_massI (a : ArcCertificate) (U : ℚ) :
    (massI a U).slow=RadialEndpoint30.massI a.slow U := by
  simp only [massI,RadialEndpoint30.massI,slow_mul,slow_point]
  rfl
@[simp] theorem slow_amplitudeI (a : ArcCertificate) (U k : ℚ) (W : Interval) :
    (amplitudeI a U k W).slow=RadialEndpoint30.amplitudeI a.slow U k W.slow := by
  simp only [amplitudeI,RadialEndpoint30.amplitudeI,slow_add,slow_massI,slow_mul,slow_point]

def NormCertificate.slow (c : NormCertificate) : RadialEndpoint30.NormCertificate :=
  ⟨c.planeA,c.lineA,c.lineC₃,c.lineC₄,c.k,c.planeBox.slow,c.lineBox.slow,
    c.planeC,c.lineC,c.planeN,c.lineN,c.planeEWeight,c.lineEWeight,c.planeE,c.lineE⟩

theorem NormCertificate.valid_slow (c : NormCertificate) (a : ArcCertificate) :
    c.Valid a → c.slow.Valid a.slow := by
  intro h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩
  have pC : c.planeC≤(RadialEndpoint30.amplitudeI a.slow (4*c.planeA) c.k c.planeBox.root.slow).lo := by
    rw [←slow_amplitudeI]
    exact h12
  have lC : c.lineC≤(RadialEndpoint30.amplitudeI a.slow (c.lineA*(6*c.lineC₃+10*c.lineC₄)) c.k c.lineBox.fourth.slow).lo := by
    rw [←slow_amplitudeI]
    exact h13
  have pN : (RadialEndpoint30.planeBound a.slow c.planeA c.k c.planeBox.slow).hi≤c.planeN^2 := by
    rw [←slow_planeBound]
    exact h14
  have lN : (RadialEndpoint30.lineBound a.slow c.lineA c.lineC₃ c.lineC₄ c.k c.lineBox.slow).hi≤c.lineN^2 := by
    rw [←slow_lineBound]
    exact h15
  have pE : c.planeE≤(RadialEndpoint30.massI a.slow c.planeEWeight).lo := by
    rw [←slow_massI]
    exact h16
  have lE : c.lineE≤(RadialEndpoint30.massI a.slow c.lineEWeight).lo := by
    rw [←slow_massI]
    exact h17
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,pC,lC,pN,lN,pE,lE⟩

end Strichartz.RadialFast30
