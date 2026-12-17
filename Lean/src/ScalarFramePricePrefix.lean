import ScalarFramePrefixCode

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X : Type} [Fintype X] [Nonempty X] {A : Env X}
  {d H : ℝ} {c : Cut} (V : Read L (fun _ => A))

theorem price_prefix (hk : 0 < k) (hd : d ≤ H)
    (b : X → 𝓞 K) (a : X → (K →+* ℂ) → ℂ) (s : (K →+* ℂ) → ℝ)
    (hb : A.Typed c.J b) (ha : A.Typed c.J a) (hs : ∀ σ, 0 ≤ s σ)
    (htap : ∀ W : World L, ∀ x, W.Sees V x →
      W.At (up d) (fun i w => b (x i w)))
    (hprior : ∀ W : World L, ∀ x, W.Sees V x →
      W.At (up H) (fun i w => modO k (b (x i w))) ∧
      W.At (up H) (fun i w => a (x i w)))
    (hm : ∀ σ, (𝔼 x, ‖adjusted k σ (b x) (a x σ)‖^2) ≤ Real.exp (s σ) ^ 2) :
    (V ⊔ Read.tapMod c H 0 b).Bound V (scale u c.J ((H-d) * ∑ σ, (s σ+7))) := by
  let R (h : ℝ) (σ : K →+* ℂ) : Read L (fun _ => A) :=
    Read.tap (up h) (fun _ x => digits (adjusted k σ (b x) (a x σ)))
  have hz (σ : K →+* ℂ) : A.Typed c.J (fun x => adjusted k σ (b x) (a x σ)) := by
    intro x y he
    dsimp only
    rw [hb he,ha he]
  have hcost : (univ.sup (R H)).Bound (univ.sup (R d))
      (∑ σ, Asymptotic.const u (c.J.mass * (H-d) * (s σ+7))) :=
    Read.bound_finset_sup fun σ _ => SectorTap.tap_floor_bound L hd (hs σ) _
      (hz σ) (hm σ)
  rw [scale_apply, ← mul_assoc,mul_sum,map_sum]
  refine (hcost.sup_left V).mono (sup_le le_sup_left (Read.le_iff.mpr ?_)) ?_
  · intro W x hx
    obtain ⟨hV,hR⟩ := World.sees_sup.mp hx
    obtain ⟨hres,hest⟩ := hprior W x hV
    have hh := at_prefix hk (x:=fun i w => b (x i w)) hres hest (fun σ =>
      (World.sees_tap.mp ((World.sees_finset_sup.mp hR).2 σ (mem_univ _))).2)
    exact World.sees_tapMod_of (hb.mono c.le) hV.assigns (World.hasTapMod_of_at
      (hV.assigns.typed (.of_forall fun _ => hb.mono c.le)) (hV.assigns.zero.map _) hh (by simp))
  refine sup_le le_rfl (Finset.sup_le fun σ _ => Read.le_iff.mpr fun W x hx =>
    World.sees_tap.mpr ⟨hx.assigns,?_⟩)
  have hh : W.At (up d) (fun i w => a (x i w)) :=
    (hprior W x hx).2.cool (fun _ => by simpa using hd)
  exact (htap W x hx).map₂ hh (fun _ z v => digits (adjusted k σ z (v σ)))

end
end Erdos137.Scalar.Frame.Cold
