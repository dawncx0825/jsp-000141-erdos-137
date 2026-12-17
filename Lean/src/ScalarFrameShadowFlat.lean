import ScalarFrameShadowSlack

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


namespace Stage

def Flat (P : Stage K A) : Prop :=
  ∃ (D : Type) (_ : Finite D) (_ : Nonempty D) (e : P.Y ≃ X × D),
    ∀ t, P.proj t = (e t).1

theorem Flat.mean {P : Stage K A} (h : P.Flat) [Fintype X] [Fintype P.Y] (f : X → ℝ) :
    (𝔼 y, f (P.proj y)) = 𝔼 x, f x := by
  obtain ⟨D,_,_,e,he⟩ := h
  let _ := Fintype.ofFinite D
  refine (Fintype.expect_equiv e _ (fun z => f z.1) (fun t => congrArg f (he t))).trans ?_
  rw [← univ_product_univ,expect_product]
  simp

theorem Flat.comp {P : Stage K A} {Q : Stage K P.env} (h : P.Flat) (k : Q.Flat) :
    (P.join Q).Flat := by
  obtain ⟨U,_,_,e,he⟩ := h
  obtain ⟨V,_,_,f,hf⟩ := k
  refine ⟨U × V,inferInstance,inferInstance,
    f.trans ((Equiv.prodCongr e (Equiv.refl V)).trans (Equiv.prodAssoc X U V)),?_⟩
  intro t
  exact (congrArg P.proj (hf t)).trans (he (f t).1)

theorem flat_place [Finite S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
    {c : Cut} {f : X → Vec K n} (hf : A.Typed c.I f) (hh : 0 ≤ h) (hs : 0 ≤ ℓ) :
    (place b hf hh hs).Flat :=
  ⟨Fresh (fun _ : Fin n => radius b f) ℓ S,inferInstance,inferInstance,Equiv.refl _,fun _ => rfl⟩

end Stage

theorem Circuit.flat [Finite S] (b : Module.Basis S ℤ (𝓞 K)) {ℓ : ℝ}
    (hh : 0 ≤ h) (hs : 0 ≤ ℓ) (C : Circuit K P n e weight I d T J)
    (ht : ∀ l i, A.Typed (I l i) (fun y => x l y i)) : (C.run b hh hs ht).work.Flat := by
  induction C generalizing X with
  | leaf =>
    exact ⟨PUnit,inferInstance,inferInstance,(Equiv.prodPUnit X).symm,fun _ => rfl⟩
  | @gate d T U a he hd C D B ih ik =>
    let Y := C.run b hh hs ht
    let Z := D.run b hh hs (through_typed ht Y.work)
    exact ((ih ht).comp (ik (through_typed ht Y.work))).comp
      (Stage.flat_place b (Runtime.product_typed a Y Z B) (Runtime.level_nonneg hh d) hs)

end
end Erdos137.Scalar.Frame.Cold.Shadow
