import ScalarFrameCarryHash
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


namespace Hashing
variable {X Y U : Type} [Fintype X] [Nonempty X] [Fintype Y] [AddCommGroup Y]
  [Fintype U] [AddCommGroup U]

theorem uniform (f g : U → Y)
    (h : ∀ y, ∃ r, ∀ u, g (u+r) - f (u+r) = g u - f u + y) :
    𝔼 u, score (f u) (g u) = 0 := by
  have he (y : Y) : 𝔼 u, score (f u) (g u + y) = 𝔼 u, score (f u) (g u) := by
    obtain ⟨r,hr⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight r) _ _ fun u => ?_
    have hx : f (u+r) = g (u+r) ↔ f u = g u + y := by
      rw [eq_comm,← sub_eq_zero,hr,show g u - f u + y = g u + y - f u by abel,sub_eq_zero,eq_comm]
    change score (f u) (g u + y) = score (f (u+r)) (g (u+r))
    simp [score,hx]
  calc
    _ = 𝔼 y : Y, 𝔼 u, score (f u) (g u + y) := by simp_rw [he];simp
    _ = 0 := by
      rw [Finset.expect_comm]
      have hz (u : U) : 𝔼 y : Y, score (f u) (g u + y) = 0 :=
        (Fintype.expect_equiv (Equiv.addLeft (g u)) _ (score (f u)) fun _ => rfl).trans (score_sum _)
      simp [hz]

theorem diff (f : X → Y) (h : 𝔼 y, skip f y < 1/2) (z : Y) :
    ∃ a b, f a - f b = z := by
  have h' : 𝔼 y, (skip f (z+y) + skip f y) < 1 := by
    rw [Finset.expect_add_distrib,Fintype.expect_equiv (Equiv.addLeft z)
      (fun i => skip f (z+i)) (skip f) (fun _ => rfl)]
    linarith
  obtain ⟨y,_,hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h'
  unfold skip at hy
  split_ifs at hy with ha hb <;> norm_num at hy
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a,b,sub_eq_iff_eq_add.mpr ha⟩

end Hashing

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
