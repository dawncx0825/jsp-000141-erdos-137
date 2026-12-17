import ScalarFrameShadowFlat

namespace Erdos137.Scalar.Frame.Cold.Shadow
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



structure Fleet (A : Env X) (x : Q → P → X → Vec K n) (e : ℝ) (H : Q → ℝ)
    (weight : P → ℝ) (I : P → Fin n → Sector) (d : ℕ) (T : Finset P)
    (J : Sector) (s : Finset Q) where
  work : Stage K A
  flat : work.Flat
  out : Q → work.Y → Vec K n
  typed : ∀ q, work.env.Typed J (out q)
  ok : ∀ {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ) (W : World L.series)
    (y : W.Val (fun _ => work.Y)) {α : ℝ}, W.Sees ((work.aux.scale α).read L) y →
      ∀ q ∈ s, ∀ i, Branch W e weight I (fun l r t w => x q l (work.proj (y t w)) r)
        (α*H q) d T J (fun t w => out q (y t w) i)

namespace Fleet
variable [Fintype S] {ℓ : ℝ}

def empty (A : Env X) (x : Q → P → X → Vec K n) (e : ℝ) (H : Q → ℝ)
    (weight : P → ℝ) (I : P → Fin n → Sector) (d : ℕ) (T : Finset P) (J : Sector) :
    Fleet A x e H weight I d T J ∅ where
  work := Stage.start K A
  flat := ⟨PUnit,inferInstance,inferInstance,(Equiv.prodPUnit X).symm,fun _ => rfl⟩
  out _ _ := 0
  typed _ _ _ _ := rfl
  ok := by intro _ _ _ _ _ _ _ i hi;exact (notMem_empty i hi).elim

def append (b : Module.Basis S ℤ (𝓞 K)) (B : Fleet A x e H weight I d T J s)
    (q : Q) (C : Circuit K P n e weight I d T J) (hh : 0 ≤ H q) (hs : 0 ≤ ℓ)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x q l y i)) : Fleet A x e H weight I d T J (insert q s) where
  work := B.work.join (C.run b hh hs (through_typed ht B.work)).work
  flat := B.flat.comp (C.flat b hh hs (through_typed ht B.work))
  out t y := if t = q then (C.run b hh hs (through_typed ht B.work)).out y else B.out t ((C.run b hh hs (through_typed ht B.work)).work.proj y)
  typed := by
    intro t
    by_cases he : t = q <;> simp [he]
    · exact (C.run b hh hs (through_typed ht B.work)).typed
    exact (B.typed t).comp (C.run b hh hs (through_typed ht B.work)).work.loc
  ok := by
    intro v κ L W z α hz t hm i
    obtain ⟨hb,hr⟩ := B.work.join_seen (C.run b hh hs (through_typed ht B.work)).work z hz
    by_cases he : t = q
    · subst t
      simp
      exact (C.run b hh hs (through_typed ht B.work)).ok L W z hr i
    simp only [he,ite_false]
    exact B.ok L W _ hb t ((mem_insert.mp hm).resolve_left he) i

end Fleet

end
end Erdos137.Scalar.Frame.Cold.Shadow
