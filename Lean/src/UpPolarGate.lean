import UpPolarLive
import UpPolarResidue
import UpPolarLayer

namespace Erdos137.Calibration
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {c : Cut}
  {W : World L} {K : Type} [Field K] [NumberField K] {n : ℕ}
  {F : Type} [Field F] [Finite F] {t : ℝ} {i : Fin n} {a : Fin n → F}

abbrev gate (L : Series u) (c : Cut) (t : ℝ) (F : Type) [AddCommGroup F] [Finite F] :=
  (Probe.mask c.J 0 (up t) : Probe L c.I (fun _ => F))

variable (Ψ : (Fin n → F) →ₗ[F] W.Val (fun _ => F))
  (R : Matrix (Fin n) (Fin n) F)

theorem combine_gate (a : Fin n → F)
    (h : ∀ j, a j ≠ 0 → W.Has (gate L c t F) (Ψ (Pi.single j 1))) :
    W.Has (gate L c t F) (Ψ a) := by
  have h₀ : a = ∑ j, a j • (Pi.single j 1 : Fin n → F) := by
    funext l
    rw [Finset.sum_apply,sum_eq_single l]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    simp
  rw [h₀,map_sum]
  refine World.has_sum fun j _ => ?_
  by_cases hz : a j = 0
  · rw [hz,zero_smul,map_zero]; exact World.has_zero
  rw [map_smul]
  exact (h j hz).mask_map c.le (fun _ => AddMonoidHom.mulLeft (a j))

theorem gate_forward {d : ℕ → ℝ} {k : ℕ}
    (ha : residueMatch R d i a k)
    (hp : ∀ j : Fin n, j.val < k → W.Has (gate L c t F) (Ψ (R j))) :
    W.Has (gate L c t F) (Ψ (a ᵥ* R)) := by
  obtain ⟨x,hx,he⟩ := ha.2.2.1
  rw [he,show x ᵥ* R = ∑ j, x j • R j by
    funext l; simp [vecMul,dotProduct],map_sum]
  refine World.has_sum fun j _ => ?_
  by_cases hj : j.val < k
  · rw [map_smul]
    exact (hp j hj).mask_map c.le (fun _ => AddMonoidHom.mulLeft (x j))
  rw [show x j = 0 from hx j (not_lt.mp hj),zero_smul,map_zero]
  exact World.has_zero

theorem gate_blank (ha : First i a)
    (hp : ∀ j, i < j → W.Has (gate L c t F) (Ψ (Pi.single j 1)))
    (h : W.Has (gate L c t F) (Ψ a)) :
    W.Has (gate L c t F) (Ψ (Pi.single i 1)) := by
  have hu : W.Has (gate L c t F) (Ψ (Pi.single i 1 - a)) := by
    refine combine_gate Ψ _ fun j hj => hp j (lt_of_not_ge ?_)
    intro hji
    apply hj
    rcases hji.eq_or_lt with rfl|hlt
    · simp [ha.1]
    simp [Pi.single_eq_of_ne hlt.ne,ha.2 j hlt]
  rw [map_sub] at hu
  simpa only [sub_add_cancel] using hu.add h

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.gate_forward
#print axioms Erdos137.Calibration.gate_blank
