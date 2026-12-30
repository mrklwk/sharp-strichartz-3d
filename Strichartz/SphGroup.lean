module

public import Strichartz.SphSum
import all Strichartz.SphSum

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-!
# A cubic estimate for lists of modes

Only the output list needs distinct angular degrees. Two applications
of Cauchy--Schwarz sum the input pairs, allowing repetitions. After
exchanging the finite sums the rate bound applies to each output.
-/
noncomputable section
open Finset
namespace Strichartz.Free.Gauss.Zonal
open Cost

private theorem two_lists (I J : Band) (x y : Index → Index → ℝ) (u v : Index → ℝ)
    (hy : ∀ a b, 0 ≤ y a b) (hu : ∀ a, 0 ≤ u a) (hv : ∀ b, 0 ≤ v b)
    (h : ∀ a b, (x a b)^2 ≤ y a b * (u a * v b)) :
    (lsum I (fun a => lsum J (x a)))^2 ≤
      lsum I (fun a => lsum J (y a)) * (lsum I u * lsum J v) := by
  refine (lsum_cs I (fun a => lsum J (x a)) (fun a => lsum J (y a))
    (fun a => lsum J (fun b => u a * v b))
    (fun a => lsum_nn fun b _ => hy a b)
    (fun a => lsum_nn fun b _ => mul_nonneg (hu a) (hv b))
    (fun a => lsum_cs J (x a) (y a) (fun b => u a * v b)
      (hy a) (fun b => mul_nonneg (hu a) (hv b)) (h a))).trans_eq ?_
  simp only [lsum_left,lsum_right]

private theorem sum_rate (p : Triple) (L : ℕ → ℕ → ℕ → ℚ) (w : Index → ℝ)
    (hw : ∀ c, 0 ≤ w c) (m Q : ℝ) (ht : ∀ c ∈ p.2.2, m^2 * totalRate L p c ≤ Q) :
    m^2 * lsum p.1 (fun a => lsum p.2.1 (fun b =>
      lsum p.2.2 (fun c => boundRate L a b c * w c))) ≤ Q * lsum p.2.2 w := by
  have he (a : Index) := lsum_comm p.2.1 p.2.2 (fun b c => boundRate L a b c * w c)
  simp_rw [he]
  rw [lsum_comm p.1 p.2.2 (fun a c => lsum p.2.1 (fun b => boundRate L a b c * w c))]
  simp only [lsum_right]
  rw [← lsum_left,← lsum_left]
  refine lsum_le fun c hc => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ht c hc) (hw c)

theorem sph_group_bound {μ : SphereMean} {L : ℕ → ℕ → ℕ → ℚ} (h : Spherical μ L)
    (S : Finset R3) (u v z : R3 → ℂ) (p : Triple) (hd : (p.2.2.map Prod.snd).Nodup)
    (m Q : ℝ) (ht : ∀ c ∈ p.2.2, m^2 * totalRate L p c ≤ Q) :
    (m * sum3 (value3 μ S u v z) p)^2 ≤ Q *
      (lsum p.1 (sphMass S u) * lsum p.2.1 (sphMass S v) * lsum p.2.2 (sphMass S z)) := by
  have hn : p.2.2.Nodup := hd.of_map _
  have hi : Set.InjOn Prod.snd (p.2.2.toFinset : Set Index) := by
    intro x hx y hy he
    exact List.inj_on_of_nodup_map hd (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy) he
  let y (a b : Index) := lsum p.2.2 (fun c => boundRate L a b c * sphMass S z c)
  have hy (a b : Index) : 0 ≤ y a b :=
    lsum_nn fun c _ => mul_nonneg (le_max_left _ _) (sphMass_nn S z c)
  have hp (a b : Index) : (lsum p.2.2 (value3 μ S u v z a b))^2 ≤
      y a b * (sphMass S u a * sphMass S v b) := by
    unfold y
    rw [lsum_of hn,lsum_of hn]
    refine (sph_pair_bound μ S u v z h a b _ hi).trans ?_
    exact mul_le_mul_of_nonneg_right (sum_le_sum (fun c _ =>
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sphMass_nn S z c)))
      (mul_nonneg (sphMass_nn S u a) (sphMass_nn S v b))
  have hb := two_lists p.1 p.2.1 (fun a b => lsum p.2.2 (value3 μ S u v z a b))
    y _ _ hy (sphMass_nn S u) (sphMass_nn S v) hp
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg m)).trans ?_
  rw [← mul_assoc,mul_comm (_ * _) (lsum p.2.2 (sphMass S z)),← mul_assoc Q]
  exact mul_le_mul_of_nonneg_right (sum_rate p L _ (sphMass_nn S z) m Q ht)
    (mul_nonneg (lsum_nn fun a _ => sphMass_nn S u a) (lsum_nn fun b _ => sphMass_nn S v b))

end Strichartz.Free.Gauss.Zonal
