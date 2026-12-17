import ScalarFramePricePrefix

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] {A : Env X}
  {d H : ℝ} {c : Cut} (V : Read L (fun _ => A))

theorem pad_prefix (hk : 0 < k) (hd : d ≤ H)
    (b : X → 𝓞 K) (z : Z → 𝓞 K)
    (a : X → (K →+* ℂ) → ℂ) (s : (K →+* ℂ) → ℝ)
    (hb : A.Typed c.J b) (ha : A.Typed c.J a) (hs : ∀ σ, 0 ≤ s σ)
    (htap : ∀ W : World L, ∀ x, W.Sees V x →
      W.HasTapMod c d 0 (fun i w => b (x i w)))
    (hprior : ∀ W : World L, ∀ x, W.Sees V x →
      W.HasTapMod c H k (fun i w => b (x i w)) ∧
      W.At (up H) (fun i w => a (x i w)))
    (hm : ∀ σ, (𝔼 x : X × Z, ‖adjusted k σ (b x.1 + k • z x.2) (a x.1 σ)‖^2)
      ≤ Real.exp (s σ) ^ 2) :
    (sectorPad V c d H b (fun w => k • z w)).cost -
      (V.prod (Read.tap (up d) (fun _ => id) :
        Read L (fun _ => Env.atom c.J Z))).cost ≤
      scale u c.J ((H-d) * ∑ σ, (s σ+7)) := by
  letI : NeZero k := ⟨hk.ne'⟩
  let U := V.prod (Read.tap (up d) (fun _ => id) : Read L (fun _ => Env.atom c.J Z))
  have ht : (A.prod (Env.atom c.J Z)).Typed c.J (fun x => b x.1 + k • z x.2) :=
    fun _ _ e => congrArg₂ (· + ·) (hb e.1) (congrArg (fun w => k • z w) (e.2 le_rfl))
  have he : (A.prod (Env.atom c.J Z)).Typed c.J (fun x => a x.1) :=
    fun _ _ e => ha e.1
  refine sub_le_iff_le_add'.mpr (price_prefix U (c:=c) hk hd _ _ s ht he hs ?_ ?_ hm).cost
  · intro W x hx
    obtain ⟨hx₁,hx₂⟩ := World.sees_prod.mp hx
    have h₁ := (htap W _ hx₁).at_exact (hx₁.assigns.typed (.of_forall fun _ => hb))
    exact h₁.map₂ (World.sees_tap.mp hx₂).2 (fun _ y w => y + k • z w)
  intro W x hx
  have hx₁ := (World.sees_prod.mp hx).1
  obtain ⟨h₁,h₂⟩ := hprior W _ hx₁
  refine ⟨?_,h₂⟩
  simpa only [map_add,map_nsmul, ModO.smul_self,add_zero] using
    h₁.at_mod (hx₁.assigns.typed (.of_forall fun _ => hb))

end
end Erdos137.Scalar.Frame.Cold
