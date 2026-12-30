module

public import Strichartz.EvenMultiplierSample
import all Strichartz.EvenMultiplierSample
public import Mathlib.Algebra.Order.Floor.Semiring
import all Mathlib.Algebra.Order.Floor.Semiring

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Interpolation covers the entire compact parameter interval. -/
noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Strichartz.Schmidt.Replace
open Free Free.Gauss.Line.Fock.Basis GaussianMoments GaussianMoments.SchurTree

theorem compact_sample_cover {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 6) :
    ∃ (i : ℕ) (t : ℝ), i ≤ 599 ∧ 0 ≤ t ∧ t ≤ 1 ∧ s=((i:ℝ)+t)/100 := by
  by_cases h : s < 6
  · let i := ⌊100*s⌋₊
    have hl : (i:ℝ) ≤ 100*s := Nat.floor_le (by positivity)
    have hu : 100*s < (i:ℝ)+1 := Nat.lt_floor_add_one _
    have hi : i < 600 := by exact_mod_cast (show (i:ℝ)<600 by linarith)
    refine ⟨i,100*s-i,by omega,by linarith,by linarith,?_⟩
    ring
  · have he : s=6 := by linarith
    exact ⟨599,1,by decide,by norm_num,by norm_num,by norm_num [he]⟩

theorem even_l2_compact {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 6)
    (z : ℂ) (b : LineH) (hb : ⟪standard 0,b⟫_ℂ = 0) :
    kappa*s^2*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2) ≤
      (A*s^3+B)*‖z‖^2+E*s^3*‖b‖^2+
      (∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
      2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ) := by
  let c := kappa*(∫ x : ℝ, coordinate x*‖(z • standard 0+b) x‖^2)
  let d := A*‖z‖^2+E*‖b‖^2
  let e := B*‖z‖^2+(∫ x : ℝ, evenMultiplier (coordinate x)*‖b x‖^2)+
    2*(∫ x : ℝ, correction (coordinate x)*⟪(z • standard 0) x,b x⟫_ℝ)
  have hc : 0 ≤ c := mul_nonneg kappa_pos.le
    (integral_nonneg (fun x => mul_nonneg (coordinate_pos x).le (sq_nonneg _)))
  have hd : 0 ≤ d := by dsimp [d,A,E]; positivity
  have hp (i : ℕ) (hi : i ≤ 600) :
      c*((i:ℝ)/100)^2 ≤ d*(((i:ℝ)/100)^3-3*((i:ℝ)/100+1/100)/40000)+e := by
    convert even_l2_sample i hi z b hb using 1 <;>
      dsimp only [c,d,e,lowerMass,sample] <;> ring
  obtain ⟨i,t,hi,ht,ht',he⟩ := compact_sample_cover hs hs'
  have h₁ : c*(((i:ℝ)+1)/100)^2 ≤
      d*((((i:ℝ)+1)/100)^3-3*(((i:ℝ)+1)/100+1/100)/40000)+e := by
    simpa only [Nat.cast_add,Nat.cast_one] using hp (i+1) (by omega)
  have h := sample_interval ht ht' hc hd (hp i (by omega)) h₁
  rw [← he] at h
  convert h using 1 <;> dsimp only [c,d,e] <;> ring

end Strichartz.Schmidt.Replace
