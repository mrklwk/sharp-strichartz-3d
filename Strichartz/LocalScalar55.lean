module

public import Strichartz.Rounded55
import all Strichartz.Rounded55
public import Strichartz.LocalCertificate44
import all Strichartz.LocalCertificate44

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Scalar certificates for the original planar block. The masks select
reflection orbits; the feature equalities and all coefficient identities
are explicit hypotheses, so supplied arrays alone cannot imply the result. -/
noncomputable section
namespace Strichartz.Med.Local55
open Finset Free.Stability.Hermite
open Strichartz.Med.Resolvent32 Strichartz.Resolvent32 Strichartz.Local44
open Strichartz.Med.Local44
open Strichartz.Free.Stability.ScalarBlock
variable {E : Type} [Fintype E]

theorem mask_pairing (a b : ℕ) (u mask : Points a b → ℝ)
    (r : Points a b) (m : ℝ)
    (hm : m = ∑ i, (Resolvent32.p a b i:ℝ)*mask i)
    (hu : ∀ i, mask i ≠ 0 → u i = u r) :
    pair univ (fun i => (Resolvent32.p a b i:ℝ)) mask u = m*u r := by
  unfold pair
  rw [hm, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : mask i = 0
  · simp only [h, mul_zero, zero_mul]
  · rw [hu i h]

theorem certificate (a b : ℕ) (mass M B : ℝ)
    (full : ℕ → ℕ → ℝ) (d A H χ₀ : Points a b → ℝ)
    (χ G : E → Points a b → ℝ) (rep₀ : Points a b) (rep : E → Points a b)
    (field₀ : ℕ → ℕ → ℝ) (field : E → ℕ → ℕ → ℝ)
    (b₀ m₀ q₀ : ℝ) (β m q P tr err : E → ℝ)
    (hM : 0 < M) (hB : 0 < B)
    (ha : ∀ i, 0 < A i)
    (hd : ∀ i, B*(Resolvent32.p a b i:ℝ) ≤ A i*d i)
    (hb : ∀ e, 0 < β e) (hb₀ : 0 < b₀)
    (hm : ∀ e, 0 ≤ m e) (hm₀ : 0 ≤ m₀)
    (hq : ∀ e, q e*β e ≤ B*m e) (hq₀ : q₀*b₀ ≤ B*m₀)
    (hmass₀ : m₀ = ∑ i, (Resolvent32.p a b i:ℝ)*χ₀ i)
    (hmass : ∀ e, m e = ∑ i, (Resolvent32.p a b i:ℝ)*χ e i)
    (hfeature₀ : ∀ i r, χ₀ i ≠ 0 → f a b i r = f a b rep₀ r)
    (hfeature : ∀ e i r, χ e i ≠ 0 → f a b i r = f a b (rep e) r)
    (hsplit : ∀ i, d i+full i.1 i.2 = mass+q₀*χ₀ i+∑ e, q e*χ e i)
    (hH : ∀ i, H i = M*χ₀ i+(∑ e, P e*χ e i)-localOp a b field₀ i.1 i.2)
    (hG : ∀ e i, G e i = M*χ e i-localOp a b (field e) i.1 i.2)
    (ht : ∀ e, B*pair univ A (G e) (G e) ≤ tr e*(M^2*β e))
    (he : ∀ e, 8*(pair univ A (G e) H-M*β e*P e)^2 ≤ err e*(M^2*β e))
    (trace : 8*(∑ e, tr e) ≤ 7*B)
    (cost : pair univ A H H+(∑ e, err e) ≤ M^2*b₀+∑ e, β e*P e^2) :
    Medium.Contra a b mass (fun i => full i.1 i.2) := by
  apply contra a b mass (fun i => full i.1 i.2)
  intro x
  let u : Points a b → ℝ := eval (fun i r => (f a b i r:ℝ)) x
  have hu₀ (i : Points a b) (hi : χ₀ i ≠ 0) : u i = u rep₀ := by
    dsimp [u, eval]
    apply sum_congr rfl
    intro r _
    rw [hfeature₀ i r hi]
  have hu (e : E) (i : Points a b) (hi : χ e i ≠ 0) : u i = u (rep e) := by
    dsimp [u, eval]
    apply sum_congr rfl
    intro r _
    rw [hfeature e i r hi]
  have hp₀ := mask_pairing a b u χ₀ rep₀ m₀ hmass₀ hu₀
  have hp (e : E) := mask_pairing a b u (χ e) (rep e) (m e) (hmass e) (hu e)
  have hp₂₀ := mask_pairing a b (fun i => (u i)^2) χ₀ rep₀ m₀ hmass₀
    (fun i hi => congrArg (fun t : ℝ => t^2) (hu₀ i hi))
  have hp₂ (e : E) := mask_pairing a b (fun i => (u i)^2) (χ e) (rep e) (m e)
    (hmass e) (fun i hi => congrArg (fun t : ℝ => t^2) (hu e i hi))
  have main : pair univ (fun i => (Resolvent32.p a b i:ℝ)) H u =
      M*m₀*u rep₀+∑ e, P e*m e*u (rep e) := by
    have hlin : pair univ (fun i => (Resolvent32.p a b i:ℝ)) H u =
        M*pair univ (fun i => (Resolvent32.p a b i:ℝ)) χ₀ u+
        (∑ e, P e*pair univ (fun i => (Resolvent32.p a b i:ℝ)) (χ e) u)-
        ∑ i, (Resolvent32.p a b i:ℝ)*localOp a b field₀ i.1 i.2*u i := by
      simp only [pair, hH, mul_sub, sub_mul, mul_add, add_mul,
        mul_sum, sum_mul, sum_sub_distrib, sum_add_distrib]
      rw [sum_comm (f := fun e i => P e*((Resolvent32.p a b i:ℝ)*χ e i*u i))]
      congr 2
      · apply sum_congr rfl; intros; ring
      · apply sum_congr rfl; intro i _
        apply sum_congr rfl; intros; ring
    rw [hlin, hp₀, residual_pairing]
    simp_rw [hp]
    simp only [sub_zero, mul_assoc]
  have aux (e : E) : pair univ (fun i => (Resolvent32.p a b i:ℝ)) (G e) u =
      M*m e*u (rep e) := by
    calc
      _ = M*pair univ (fun i => (Resolvent32.p a b i:ℝ)) (χ e) u-
          ∑ i, (Resolvent32.p a b i:ℝ)*localOp a b (field e) i.1 i.2*u i := by
        simp only [pair, hG, mul_sub, sub_mul, mul_sum, sum_sub_distrib]
        congr 1
        apply sum_congr rfl; intros; ring
      _ = _ := by rw [hp, residual_pairing]; ring
  have bound := rounded univ univ (fun i => (Resolvent32.p a b i:ℝ)) A d u H G
    β m q (fun e => u (rep e)) P tr err b₀ m₀ q₀ (u rep₀) M B hM hB
    (fun i _ => ha i) (fun _ _ => Nat.cast_nonneg _) (fun i _ => hd i)
    (fun e _ => hb e) hb₀ (fun e _ => hm e) hm₀ (fun e _ => hq e) hq₀
    main (fun e _ => aux e) (fun e _ => ht e) (fun e _ => he e) trace cost
  have split : (∑ i, (Resolvent32.p a b i:ℝ)*(mass-full i.1 i.2)*(u i)^2) =
      (∑ i, (Resolvent32.p a b i:ℝ)*d i*(u i)^2)-
      (m₀*q₀*(u rep₀)^2+∑ e, m e*q e*(u (rep e))^2) := by
    have hs (i : Points a b) : mass-full i.1 i.2 = d i-q₀*χ₀ i-∑ e, q e*χ e i := by
      linarith only [hsplit i]
    simp only [hs, mul_sub, sub_mul, mul_sum, sum_mul, sum_sub_distrib]
    have hfirst : (∑ i, (Resolvent32.p a b i:ℝ)*(q₀*χ₀ i)*(u i)^2) =
        m₀*q₀*(u rep₀)^2 := by
      calc
        _ = q₀*pair univ (fun i => (Resolvent32.p a b i:ℝ)) χ₀ (fun i => (u i)^2) := by
          rw [pair, mul_sum]; apply sum_congr rfl; intros; ring
        _ = _ := by rw [hp₂₀]; ring
    have hrest : (∑ i, ∑ e, (Resolvent32.p a b i:ℝ)*(q e*χ e i)*(u i)^2) =
        ∑ e, m e*q e*(u (rep e))^2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      calc
        _ = q e*pair univ (fun i => (Resolvent32.p a b i:ℝ)) (χ e) (fun i => (u i)^2) := by
          rw [pair, mul_sum]; apply sum_congr rfl; intros; ring
        _ = _ := by rw [hp₂ e]; ring
    rw [hfirst, hrest]
    ring
  have hnonneg : 0 ≤ ∑ i, (Resolvent32.p a b i:ℝ)*(mass-full i.1 i.2)*(u i)^2 := by
    rw [split]; linarith only [bound]
  have energy_eq : (∑ i, (Resolvent32.p a b i:ℝ)*(mass-full i.1 i.2)*(u i)^2) =
      mass*energy (fun i => (Resolvent32.p a b i:ℝ)) (fun _ => 1)
        (fun i r => (f a b i r:ℝ)) x-
      energy (fun i => (Resolvent32.p a b i:ℝ)) (fun i => full i.1 i.2)
        (fun i r => (f a b i r:ℝ)) x := by
    simp only [energy, mul_one, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [u]; ring
  rw [energy_eq, frame] at hnonneg
  linarith only [hnonneg]

#print axioms certificate
end Strichartz.Med.Local55
