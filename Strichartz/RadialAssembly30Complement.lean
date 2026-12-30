module

public import Strichartz.RadialAssembly30Parameters
import all Strichartz.RadialAssembly30Parameters

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! The complementary line arc produces exactly the alternating signs
in the common scalar table. -/
noncomputable section
open Real
namespace Strichartz.ArcBounds

theorem arcCoefficient_complement {n : ℕ} (hn : 0<n) (φ : ℝ) :
    (arcCoefficient (π-φ) n).re=-((-1:ℝ)^n*(arcCoefficient φ n).re) := by
  rw [arcCoefficient_pos _ hn,arcCoefficient_pos _ hn]
  simp only [Complex.ofReal_re]
  rw [mul_sub,sin_nat_mul_pi_sub]
  ring

end Strichartz.ArcBounds
namespace Strichartz.Free.Stability.SixProbe.RadialLine

theorem lineTailCoeff_complement (A c₃ c₄ φ k z : ℝ) (n : ℕ) :
    lineTailCoeff A c₃ c₄ (π-φ) k z n=
      factor (n+2)*(((-1:ℝ)^(n+2))*(A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2))*
        (ArcBounds.arcCoefficient φ (n+2)).re)+k*√(√(1-z^2))*z^(n+2)) := by
  rw [lineTailCoeff,lineTestCoeff,if_neg (by omega : n+2≠0),mul_zero,zero_sub,
    ArcBounds.arcCoefficient_complement (by omega)]
  ring

theorem lineTailCoeff_complement_sq (A c₃ c₄ φ k z : ℝ) (n : ℕ) :
    lineTailCoeff A c₃ c₄ (π-φ) k z n^2=
      factor (n+2)^2*(A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2))*
        (ArcBounds.arcCoefficient φ (n+2)).re+
          ((-1:ℝ)^(n+2))*k*√(√(1-z^2))*z^(n+2))^2 := by
  rw [lineTailCoeff_complement,mul_pow]
  congr 1
  let e := (-1:ℝ)^(n+2)
  have he : e^2=1 := by
    dsimp only [e]
    rw [←pow_mul,mul_comm (n+2) 2,pow_mul]
    norm_num
  let v := A*(6*c₃*(2/3)^(n+2)+10*c₄*(2/5)^(n+2))*(ArcBounds.arcCoefficient φ (n+2)).re
  let w := k*√(√(1-z^2))*z^(n+2)
  have hh : (e*v+w)^2=(v+e*w)^2 := by
    linear_combination (v^2-w^2)*he
  convert hh using 1 <;> dsimp only [e,v,w] <;> ring

end Strichartz.Free.Stability.SixProbe.RadialLine
