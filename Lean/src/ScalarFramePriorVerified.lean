import ScalarFramePriorRealize
import ScalarFrameShadowGroup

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




def Verified (F : Fleet A x e H weight I d T J s)
    (C : Q → Circuit K P n e weight I d T J) :=
  ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (W : World L.series)
    (z : W.Val (fun _ => F.work.Y)), W.Sees ((F.work.aux.scale 1).read L) z →
      ∀ q ∈ s, Term W (fun l i w => x q l (F.work.proj (z i w))) (H q) (C q)
        (fun i w => F.out q (z i w))

namespace Verified
variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
  (C : Q → Circuit K P n e weight I d T J)
  (ht : ∀ q l i, A.Typed (I l i) (fun y => x q l y i))
  (hh : ∀ q, 0 ≤ H q) (hs : 0 ≤ ℓ)

theorem append (F : Fleet A x e H weight I d T J s) (hv : Verified F C) (q : Q) :
    Verified (F.append b q (C q) (hh q) hs (ht q)) C := by
  intro v κ L W z hz r hr
  let R := (C q).run b (hh q) hs (through_typed (ht q) F.work)
  obtain ⟨h₁,h₂⟩ := F.work.join_seen R.work z hz
  change Term W (fun l i w => x r l (F.work.proj (R.work.proj (z i w)))) (H r) (C r)
    (fun i w => if r = q then R.out (z i w) else F.out r (R.work.proj (z i w)))
  by_cases he : r = q
  · subst r
    simp only [ite_true,eq_self]
    exact realize b (hh q) hs (C q) (through_typed (ht q) F.work) z h₂
  simp only [he,ite_false]
  exact hv L W _ h₁ r ((mem_insert.mp hr).resolve_left he)

include ht hh hs in
theorem generate (Y : Q → P → ℝ) (hY : ∀ q l, 0 ≤ Y q l)
    (hy : ∀ q l t i, Within b (Y q l) (x q l t i))
    (s : Finset Q) :
    ∃ F : Fleet A x e H weight I d T J s, Verified F C ∧
      F.work.err ≤ ∑ q ∈ s, (gateCount (C q):ℝ) * rate (Nat.card (Fin n × S))
        (levelTop (H q) (d+T.card)) ((C q).width b (Y q) ℓ) ℓ ∧
      ∀ q ∈ s, ∀ t i, Within b ((C q).width b (Y q) ℓ) (F.out q t i) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Fleet.empty A x e H weight I d T J,?_,?_,by simp⟩
    · intro _ _ _ _ _ _ _ h
      exact (notMem_empty _ h).elim
    rw [sum_empty]
    exact le_rfl
  | @insert q s hq ih =>
    obtain ⟨F,hv,he,hf⟩ := ih
    let R := (C q).run b (hh q) hs (through_typed (ht q) F.work)
    refine ⟨F.append b q (C q) (hh q) hs (ht q),append b C ht hh hs F hv q,?_,?_⟩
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
