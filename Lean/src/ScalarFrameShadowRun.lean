import ScalarFrameShadowGate

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Finite X] [Nonempty X] {A : Env X} {x : P → X → Vec K n}


variable [Finite S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}

def Circuit.run (hh : 0 ≤ h) (hs : 0 ≤ ℓ)
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)) : Runtime A x e h weight I d T J := by
  induction C generalizing X with
  | leaf l hw hi M => exact Runtime.leaf ht l hw hi M
  | gate a he hd _ _ B ih ik =>
    let Y := ih ht
    let Z := ik (through_typed ht Y.work)
    exact Runtime.gate b a Y Z B hh hs he hd

theorem Circuit.runs (hh : 0 ≤ h) (hs : 0 ≤ ℓ)
    (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i))
    {α : ℝ} (z : W.Val (fun _ => (C.run b hh hs ht).work.Y))
    (hz : W.Sees ((((C.run b hh hs ht).work.aux).scale α).read L) z) (i : Fin n) :
    Branch W e weight I
      (fun l j s w => x l ((C.run b hh hs ht).work.proj (z s w)) j) (α*h) d T J
      (fun s w => (C.run b hh hs ht).out (z s w) i) :=
  (C.run b hh hs ht).ok L W z hz i

def gateCount (C : Circuit K P n e weight I d T J) : ℕ := by
  induction C with
  | leaf => exact 0
  | gate _ _ _ _ _ _ ih ik => exact ih + ik + 1

omit [NumberField K] in
theorem gateCount_card (C : Circuit K P n e weight I d T J) : gateCount C + 1 = T.card := by
  induction C with
  | leaf => exact (Finset.card_singleton _).symm
  | gate _ _ hd _ _ _ ih ik =>
    rw [Finset.card_union_of_disjoint hd,← ih,← ik]
    unfold gateCount
    simp only
    omega

end
end Erdos137.Scalar.Frame.Cold.Shadow
