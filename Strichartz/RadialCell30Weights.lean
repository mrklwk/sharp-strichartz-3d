module

public import Strichartz.RadialCell30Geometry
import all Strichartz.RadialCell30Geometry

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The rational certificate weights are exactly the amplitude-dependent
weights of the physical two-arc data. -/
noncomputable section
namespace Strichartz.Free.Stability.SixProbe.RadialEndpoint30

namespace RationalTimeRow

theorem coefficient₁_cast (r : RationalTimeRow) :
    (r.coefficients 1:ℝ)=r.real.coefficients.c₁ := by
  cases h : r.third
  · simp only [coefficients,real,h,Bool.false_eq_true,if_false]
    change ((17421/10000:ℚ):ℝ)=(17421/10000:ℝ)
    norm_num
  · simp only [coefficients,real,h,if_true]
    change ((15551/10000:ℚ):ℝ)=(15551/10000:ℝ)
    norm_num

theorem coefficient₃_cast (r : RationalTimeRow) :
    (r.coefficients 3:ℝ)=r.real.coefficients.c₃ := by
  cases h : r.third
  · simp only [coefficients,real,h,Bool.false_eq_true,if_false]
    change ((7020/10000:ℚ):ℝ)=(7020/10000:ℝ)
    norm_num
  · simp only [coefficients,real,h,if_true]
    change ((7850/10000:ℚ):ℝ)=(7850/10000:ℝ)
    norm_num

theorem coefficient₄_cast (r : RationalTimeRow) :
    (r.coefficients 4:ℝ)=r.real.coefficients.c₄ := by
  cases h : r.third
  · simp only [coefficients,real,h,Bool.false_eq_true,if_false]
    change ((10641/10000:ℚ):ℝ)=(10641/10000:ℝ)
    norm_num
  · simp only [coefficients,real,h,if_true]
    change ((7554/10000:ℚ):ℝ)=(7554/10000:ℝ)
    norm_num

theorem data_match (r : RationalTimeRow) (t : ℝ) :
    Decomposition.CoefficientsMatch (r.real.data t) Center.Coefficients.secondRow ∨
    Decomposition.CoefficientsMatch (r.real.data t) Center.Coefficients.thirdRow := by
  have hh := TwoArcs.fromParameters_match r.real.coefficients r.real.a r.real.β
    r.real.j r.real.p r.real.q₀ r.real.q₁ t
  cases h : r.third
  · exact Or.inl (by simpa only [TwoArcs.TimeRow.data,real,h,Bool.false_eq_true,if_false] using hh)
  · exact Or.inr (by simpa only [TwoArcs.TimeRow.data,real,h,if_true] using hh)

end RationalTimeRow
namespace CellGeometry
variable (g : CellGeometry) (n : NormCertificate) (t : TimeCertificate)

theorem planeWeight_cast : (planeWeight t:ℝ)=
    TwoArcs.α*2*t.row.real.coefficients.c₁*((t.row.q₁:ℝ)-(t.row.q₀:ℝ)) := by
  simp only [planeWeight,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,
    t.row.coefficient₁_cast,TwoArcs.α]

theorem lineWeight_cast : (lineWeight t:ℝ)=
    TwoArcs.α*((t.row.q₀:ℝ)⁻¹^2-(t.row.q₁:ℝ)⁻¹^2) := by
  simp only [lineWeight,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,
    Rat.cast_pow,Rat.cast_inv,TwoArcs.α]

theorem lineThird_cast : (lineThird t:ℝ)=t.row.real.coefficients.c₃ :=
  t.row.coefficient₃_cast

theorem lineFourth_cast : (lineFourth t:ℝ)=t.row.real.coefficients.c₄*(805/1000) := by
  simp only [lineFourth,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,t.row.coefficient₄_cast]

theorem real_weights (hm : g.Matches n t) :
    (n.planeA:ℝ)=TwoArcs.α*2*t.row.real.coefficients.c₁*((t.row.q₁:ℝ)-(t.row.q₀:ℝ))*(g.ηP:ℝ)^3 ∧
    (n.lineA:ℝ)=TwoArcs.α*((t.row.q₀:ℝ)⁻¹^2-(t.row.q₁:ℝ)⁻¹^2) ∧
    (n.lineC₃:ℝ)=t.row.real.coefficients.c₃*(g.ηL:ℝ)^5 ∧
    (n.lineC₄:ℝ)=(t.row.real.coefficients.c₄*(805/1000))*(g.ηL:ℝ)^9 ∧
    (n.planeEWeight:ℝ)=-3*(TwoArcs.α*2*t.row.real.coefficients.c₁*((t.row.q₁:ℝ)-(t.row.q₀:ℝ)))*(g.ηP:ℝ)^4 ∧
    (n.lineEWeight:ℝ)=-(TwoArcs.α*((t.row.q₀:ℝ)⁻¹^2-(t.row.q₁:ℝ)⁻¹^2))*
      (5*t.row.real.coefficients.c₃*(g.ηL:ℝ)^6+9*(t.row.real.coefficients.c₄*(805/1000))*(g.ηL:ℝ)^10) := by
  obtain ⟨hA,hB,h₃,h₄,hE,hF,rest⟩ := hm
  have cv (a b : ℚ) (h : a=b) : (a:ℝ)=(b:ℝ) := congrArg (fun q : ℚ => (q:ℝ)) h
  have hA' := cv _ _ hA
  have hB' := cv _ _ hB
  have h₃' := cv _ _ h₃
  have h₄' := cv _ _ h₄
  have hE' := cv _ _ hE
  have hF' := cv _ _ hF
  simp only [Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_neg,Rat.cast_ofNat,
    planeWeight_cast,lineWeight_cast,lineThird_cast,lineFourth_cast] at hA' hB' h₃' h₄' hE' hF'
  exact ⟨hA',hB',h₃',h₄',hE',hF'⟩

end CellGeometry
end Strichartz.Free.Stability.SixProbe.RadialEndpoint30
