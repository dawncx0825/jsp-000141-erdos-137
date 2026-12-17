import ScalarFramePriorRobust

namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}


namespace Robust

def swap (X Y D : Type) : (X × Y) × D ≃ (X × D) × Y where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Finite X] [Nonempty X] in
theorem swap_env {Y D : Type} (A : Env X) (N : Env Y) (B : Env D) :
    ((A.prod N).prod B).IsIso ((A.prod B).prod N) (swap X Y D) :=
  fun _ _ _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

variable {J S : Type} [Fintype J] [Finite S] {c : Cut} {f : X → J → 𝓞 K}
    (b : Module.Basis S ℤ (𝓞 K)) (hf : A.Typed c.I f) (r : J → ℝ) (ℓ : ℝ)
    {H R : ℝ}

set_option maxHeartbeats 550000 in
theorem box (hH : 0 ≤ H) (hR : 0 ≤ R) (hℓ : 0 ≤ ℓ) (hr : ∀ j, 0 ≤ r j)
    (hub : ∀ j, r j ≤ R) (hx : ∀ x j i, |(b.equivFun (f x j) i : ℝ)| ≤ Real.exp (r j)) :
    Robust (Shadow.Stage.box b hf r ℓ hH hR hℓ hr hub hx) where
  prod := by
    exact ⟨⟨Fresh r ℓ S, Env.atom c.J _,Equiv.refl _,fun _ _ _ => Iff.rfl,fun _ => rfl⟩⟩
  low := by
    intro v κ L Y _ _ N V
    let B := Env.atom c.J (Fresh r ℓ S)
    let fn : (X × Fresh r ℓ S) × Y → X × Y := fun z => (z.1.1,z.2)
    have hn : ((A.prod B).prod N).Local (A.prod N) fn :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have he := swap_env A N B
    change V.cost+Asymptotic.const L.U (seed r ℓ c S H) ≤
      (V.comap (B:=fun _ => (A.prod B).prod N) (fun _ => fn) ⊔
        ((tests b hf r ℓ H).read L).left (fun _ => N)).cost
    rw [← Read.cost_comap (.of_forall fun _ => he),
      Read.comap_sup (.of_forall fun _ => he.local),Read.left,
      Read.comap_comap (.of_forall fun _ => hn) (.of_forall fun _ => he.local),
      Read.comap_comap (.of_forall fun _ => Env.local_fst) (.of_forall fun _ => he.local)]
    have hft : (A.prod N).Typed c.I (fun z => f z.1) := hf.comp Env.local_fst
    have ht := lower b hft r ℓ L hH V
    have hw : ((A.prod N).prod B).Local (A.prod B) (fun z => (z.1.1,z.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    change _ ≤ (V.comap (B:=fun _ => (A.prod N).prod B) (fun _ => Prod.fst) ⊔
      ((tests b hf r ℓ H).read L).comap (fun _ z => (z.1.1,z.2))).cost
    simp only [tests,Test.read_sum,Test.read_tap,Tap.read] at ht ⊢
    rw [Read.comap_finset_sup (.of_forall fun _ => hw)]
    simp_rw [Read.comap_tapMod hw (raw_typed b hf r ℓ _)]
    exact ht
  high L := cheap b hf r ℓ L hH hR hℓ hr hub hx

end Robust

end
end Erdos137.Scalar.Frame.Cold.Prior
