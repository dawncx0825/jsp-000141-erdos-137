import ScalarFrameCarryOnto
namespace Erdos137.Scalar.Frame.Cold.Prior.Carry
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Shadow
open Real (log)
open scoped Classical BigOperators
noncomputable section
variable {R F : Type} [CommRing R] [Field F]


variable {K : Type} [Field K] [NumberField K] {n : ℕ}
namespace Bundle
variable {U : Type} [AddCommGroup U] (J : Type) [Fintype J] (g : Vec K n →+ U)

def align (n : ℕ) : (J × Fin n) ≃ Fin (Fintype.card J*n) :=
  (Equiv.prodCongr (Fintype.equivFin J) (Equiv.refl _)).trans finProdFinEquiv

def replicate : Vec K (Fintype.card J*n) →+ (J → U) where
  toFun := fun z j => g (fun i => z (align J n (j,i)))
  map_zero' := by ext; exact g.map_zero
  map_add' := by
    intro x y
    ext j
    exact g.map_add (fun i => x (align J n (j,i))) (fun i => y (align J n (j,i)))

omit [NumberField K] in
theorem replicate_onto (hg : Function.Surjective g) : Function.Surjective (replicate J g) := by
  intro y
  let s : J → Vec K n := fun j => (hg (y j)).choose
  refine ⟨fun i => s ((align J n).symm i).1 ((align J n).symm i).2,?_⟩
  funext j
  simp only [replicate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Equiv.symm_apply_apply]
  exact (hg (y j)).choose_spec

variable [Finite U]
def small (hg : Function.Surjective g) (y : U) : Vec K n := fun i =>
  ModO.rep (RingOfIntegers.basis K) (modO (Nat.card U) ((hg y).choose i))

theorem small_bound (hg : Function.Surjective g) (y : U) (i : Fin n) :
    Within (RingOfIntegers.basis K) (log (Nat.card U)) (small g hg y i) := by
  let _ : NeZero (Nat.card U) := ⟨Nat.card_pos.ne'⟩
  intro j
  obtain ⟨h₁,h₂⟩ := ModO.rep_bound (RingOfIntegers.basis K)
    (modO (Nat.card U) ((hg y).choose i)) j
  rw [Real.exp_log (show 0 < (Nat.card U:ℝ) by exact_mod_cast Nat.card_pos (α:=U))]
  unfold small
  rw [abs_of_nonneg (by exact_mod_cast h₁)]
  exact_mod_cast h₂.le

omit [Finite U] in
theorem small_eq (hg : Function.Surjective g) (y : U) : g (small g hg y) = y := by
  let x := (hg y).choose
  have hx : g x = y := (hg y).choose_spec
  have h : ∀ i, (Nat.card U:𝓞 K) ∣ small g hg y i - x i := by
    intro i
    rw [← modO_eq_zero,map_sub,small,ModO.modO_rep]
    exact sub_self _
  choose z hz using h
  have he : small g hg y - x = Nat.card U • z := funext fun i => by
    rw [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,hz]
  refine Eq.trans ?_ hx
  rw [← sub_eq_zero,← map_sub,he,map_nsmul]
  exact card_nsmul_eq_zero'

end Bundle

end
end Erdos137.Scalar.Frame.Cold.Prior.Carry
