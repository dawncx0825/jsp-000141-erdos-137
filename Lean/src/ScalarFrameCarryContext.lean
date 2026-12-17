import ScalarFrameCarryKernel
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]

variable {K : Type} [Field K] [NumberField K] {δ : 𝓞 K} {I : Type} [Fintype I]
  {n : ℕ}

structure Context (K : Type) [Field K] [NumberField K] (I : Type) where
  v : I → FinPlace K
  injective : Function.Injective v
  δ : 𝓞 K
  divides : ∀ i, δ ∈ (v i).asIdeal
  simple : ∀ i, δ ∉ (v i).asIdeal^2

namespace Context
variable (c : Context K I) (hp : 0 < n) (D : I → ℕ)

abbrev Global := ∀ i, Local.Layers (c.divides i) (c.simple i) hp (D i)
def reduce : Vec K n →+ c.Global hp D := AddMonoidHom.pi fun i =>
  Local.key (c.divides i) (c.simple i) hp (D i)

theorem surj : Function.Surjective (c.reduce hp D) := by
  intro x
  choose y hy using fun i => Local.key_surj (c.divides i) (c.simple i) hp (D i) (x i)
  choose z hz using fun j : Fin n => Local.simultaneous c.v c.injective D (fun i => y i j)
  refine ⟨z,funext fun i => ?_⟩
  exact (Local.equal (c.divides i) (c.simple i) hp (Nat.le_mul_of_pos_left _ hp)
    z (y i) (fun j => hz j i)).trans (hy i)

theorem size : Nat.card (c.Global hp D) = ∏ i, (c.v i).asIdeal.absNorm ^ D i := by
  rw [Global,Nat.card_pi]
  exact prod_congr rfl (fun _ _ => Local.size ..)

theorem positive : 0 < Nat.card (c.Global hp D) := by
  rw [c.size hp D]
  refine Finset.prod_pos fun i _ => ?_
  rw [(c.v i).absNorm_eq]
  exact pow_pos (pow_pos (c.v i).resPrime.property.pos _) _

theorem finite : Finite (c.Global hp D) := (Nat.card_pos_iff.mp (c.positive hp D)).2

theorem capacity :
    log (Nat.card (c.Global hp D)) =
      ∑ i, D i * ((c.v i).f * log (c.v i).resPrime.val) := by
  simp only [c.size hp D,Nat.cast_prod,FinPlace.absNorm_eq,Nat.cast_pow]
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  intro i _
  exact pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast (c.v i).resPrime.property.ne_zero))

end Context

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
