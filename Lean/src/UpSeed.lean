import GeomSeed
import Mathlib.Logic.Equiv.Fin.Basic
namespace Erdos137.Relative.Joint.Noise
open OAI.NumberTheory.Beal Finset
open scoped OAI.NumberTheory.Beal.Seed Classical BigOperators
noncomputable section
variable {F : Type} [Field F] [CharZero F] [IsAlgClosed F]

private theorem reindex_roots {n : ℕ} [NeZero n] {z w : ℂ}
    (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, z ^ (e i).val = w ^ i.val := by
  have h (i : Fin n) : ∃ j : Fin n, z ^ j.val = w ^ i.val := by
    obtain ⟨j,hj,he⟩ := hz.eq_pow_of_pow_eq_one
      (show (w ^ i.val)^n = 1 by rw [← pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow])
    exact ⟨⟨j,hj⟩,he⟩
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b he
    exact Fin.ext (hw.pow_inj a.isLt b.isLt (by rw [← hf,← hf,he]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

private theorem duplicated {n : ℕ} (hn : 1 < n) {z w : ℂ}
    (hz : IsPrimitiveRoot z (n-1)) (hw : IsPrimitiveRoot w (n-1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, z ^ ((e i).val-1) = w ^ (i.val-1) := by
  cases n with
  | zero => omega
  | succ n =>
    haveI : NeZero n := ⟨by omega⟩
    obtain ⟨f,hf⟩ := reindex_roots (n:=n) hz hw
    refine ⟨((finSuccEquiv n).trans (Equiv.optionCongr f)).trans (finSuccEquiv n).symm,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using hf i

theorem seed_perm (τ σ : F →+* ℂ) (b : ℝ) :
    ∃ e : Equiv.Perm (Seed b), ∀ x, σ (Seed.value F (e x)) = τ (Seed.value F x) := by
  letI : Fintype (Seed.Index b) := Fintype.ofFinite _
  have h (p : Seed.Index b) :
      ∃ e : Equiv.Perm (Fin (Seed.q p.val (Seed.cutoff b))),
        ∀ j, σ (Seed.slot F (p:=p.val) (n:=Seed.cutoff b) (e j)) =
          τ (Seed.slot F (p:=p.val) (n:=Seed.cutoff b) j) := by
    have hr := Seed.root_isPrimitiveRoot F p.val (Seed.cutoff b)
    obtain ⟨e,he⟩ := duplicated (Seed.one_lt_q p.val (Seed.cutoff b))
      (hr.map_of_injective σ.injective) (hr.map_of_injective τ.injective)
    exact ⟨e,fun j => by simpa only [Seed.slot,map_pow] using he j⟩
  choose f hf using h
  refine ⟨Equiv.piCongrRight f,fun x => ?_⟩
  rw [Seed.value_eq,Seed.value_eq,map_prod,map_prod]
  exact prod_congr rfl fun p _ => hf p (x p)

end
end Erdos137.Relative.Joint.Noise
#print axioms Erdos137.Relative.Joint.Noise.seed_perm
