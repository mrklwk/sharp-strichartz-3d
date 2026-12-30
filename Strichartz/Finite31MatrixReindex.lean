module

public import Strichartz.Finite31MatrixInterfaces
import all Strichartz.Finite31MatrixInterfaces

import all Init.Data.Nat.Fold
import all Init.Data.Rat.Basic

set_option backward.isDefEq.respectTransparency false

@[expose] public section

/-! Integer trace checks can use a plain finite index type. Identification
with the mathematical representatives is required only for the first matrix. -/
noncomputable section
namespace Strichartz.Free.Gauss.RatTest

theorem Positive.comp31 {X Y : Type} {K : Mat Y} (h : Positive K) (f : X → Y) :
    Positive (fun i j => K (f i) (f j)) := by
  obtain ⟨ι,hi,F,hF⟩ := h
  exact ⟨ι,hi,fun i k => F (f i) k,fun i j => hF (f i) (f j)⟩

end Strichartz.Free.Gauss.RatTest
namespace Strichartz.Free.Stability.Hermite.Squares
open Gauss

theorem Good.of_scaled_trace_on31 {j a b : ℕ} {Y : Type} [Fintype Y]
    (M : Bareiss.ZMat Y) (c : ℤ) (ps : List Y)
    (f : Representatives a b → Y) (hc : 0 < c)
    (he : ∀ i k, (data j).matrix (row j) a b i k = Bareiss.lift M 1 c (f i) (f k))
    (hr : Bareiss.run M 1 ps = true) : Good j a b := by
  apply Good.of_positive31
  have hp := (Bareiss.sound hr (by norm_num : (0:ℤ)<1) hc).comp31 f
  have hM : (data j).matrix (row j) a b =
      fun i k => Bareiss.lift M 1 c (f i) (f k) := funext fun i => funext (he i)
  rw [hM]
  exact hp

#print axioms Good.of_scaled_trace_on31
end Strichartz.Free.Stability.Hermite.Squares
