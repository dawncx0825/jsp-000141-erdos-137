import ScalarFramePriorRobustRun

namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} 
  {Q : Type} {x : Q → P → X → Vec K n} {H : Q → ℝ} {s : Finset Q}




namespace Verified
variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
  (C : Q → Circuit K P n e weight I d T J)
  (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
  (hh : ∀ q, 0 ≤ H q) (hs : 0 ≤ ℓ)

include ht hh hs in
theorem assemble (Y : Q → P → ℝ) (hY : ∀ q l, 0 ≤ Y q l)
    (hy : ∀ q l t i, Within b (Y q l) (x q l t i))
    (s : Finset Q) :
    ∃ F : Fleet A x e H weight I d T J s, Robust F.work ∧ Verified F C ∧
      F.work.err ≤ ∑ q ∈ s, (gateCount (C q):ℝ) * rate (Nat.card (Fin n × S))
        (levelTop (H q) (d+T.card)) ((C q).width b (Y q) ℓ) ℓ ∧
      ∀ q ∈ s, ∀ t i, Within b ((C q).width b (Y q) ℓ) (F.out q t i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fleet.empty A x e H weight I d T J,Robust.start K A,?_,?_,by simp⟩
    · intro _ _ _ _ _ _ _ h
      exact (notMem_empty _ h).elim
    rw [sum_empty]
    exact le_rfl
  | @insert q s hq ih =>
    obtain ⟨F,hrob,hv,he,hf⟩ := ih
    let R := (C q).run b (hh q) hs (through_typed (ht q) F.work)
    refine ⟨F.append b q (C q) (hh q) hs (ht q),hrob.join
      (robust_run b (hh q) hs (C q) (through_typed (ht q) F.work)), append b C ht hh hs F hv q,?_,?_⟩
    · rw [sum_insert hq]
      exact add_le_add ((C q).error_bound b (hh q) hs (hY q) (through_typed (ht q) F.work)
        (fun l t => hy q l (F.work.proj t)) le_rfl le_rfl) he
    intro z hz t i
    change Within b ((C z).width b (Y z) ℓ)
      ((if z = q then R.out t else F.out z (R.work.proj t)) i)
    by_cases h : z = q
    · subst z
      rw [ite_eq_left rfl]
      exact (C q).output_bound b (hh q) hs (hY q) (through_typed (ht q) F.work)
        (fun l t => hy q l (F.work.proj t)) t i
    rw [ite_eq_right h]
    exact hf z ((mem_insert.mp hz).resolve_left h) _ i
end Verified

end
end Erdos137.Scalar.Frame.Cold.Prior
