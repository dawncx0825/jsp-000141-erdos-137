import ScalarFramePadPrefix
import ScalarFrameProgress

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical BigOperators
noncomputable section
variable {K : Type} [Field K] [NumberField K] {k n : ℕ}
  {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Z : Type} [Fintype X] [Nonempty X] [Fintype Z] [Nonempty Z] {A : Env X}
  {c : Cut} (V : Read L (fun _ => A)) [Fact (¬ CountableInterFilter u.toFilter)]

def PriorOnly (b : Fin n → X → 𝓞 K) (a : Fin n → X → (K →+* ℂ) → ℂ) : Prop :=
  ∀ i x y, (∀ j < i, b j x = b j y) → a i x = a i y

theorem predict {H : Fin n → ℝ} {i : Fin n} {b : Fin n → X → 𝓞 K}
    {a : Fin n → X → (K →+* ℂ) → ℂ}
    (hb : ∀ i, A.Typed c.J (b i)) (ha : PriorOnly b a) (hH : Antitone H)
    {W : World L} {x : W.Val (fun _ => X)}
    (hx : W.Sees (progress V (fun j => Read.tapMod c (H j) 0 (b j)) i.val) x) :
    W.At (up (H i)) (fun l z => a i (x l z)) := by
  have ht : W.At (up (H i)) (fun l z (j : {j // j < i}) => b j.val (x l z)) :=
    World.at_pi.mpr fun j => (previous V (c:=c) (fun i => (hb i).mono c.le) hH hx j.val
      j.property).at_exact (hx.assigns.typed (.of_forall fun _ => hb j.val))
  exact ht.of_factors (.of_forall fun _ _ _ he => ha _ _ _ fun j hj => congrFun he ⟨j,hj⟩)

theorem pad_total (hk : 0 < k) (d H : Fin n → ℝ) (hd : ∀ i, d i ≤ H i) (hH : Antitone H)
    (b : Fin n → X → 𝓞 K) (z : Z → 𝓞 K)
    (a : Fin n → X → (K →+* ℂ) → ℂ) (s : Fin n → (K →+* ℂ) → ℝ)
    (hb : ∀ i, A.Typed c.J (b i)) (ha : PriorOnly b a) (hs : ∀ i σ, 0 ≤ s i σ)
    (htap : ∀ W : World L, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (d i) 0 (fun l w => b i (x l w)))
    (hprior : ∀ W : World L, ∀ x, W.Sees V x →
      ∀ i, W.HasTapMod c (H i) k (fun l w => b i (x l w)))
    (hm : ∀ i σ, (𝔼 x : X × Z, ‖adjusted k σ (b i x.1 + k • z x.2) (a i x.1 σ)‖^2)
      ≤ Real.exp (s i σ) ^ 2) :
    (∑ i : Fin n,
      let U := progress V (fun j => Read.tapMod c (H j) 0 (b j)) i.val
      (sectorPad U c (d i) (H i) (b i) (fun w => k • z w)).cost -
        (U.prod (Read.tap (up (d i)) (fun _ => id) :
          Read L (fun _ => Env.atom c.J Z))).cost)
    ≤ scale u c.J (∑ i, (H i-d i) * ∑ σ, (s i σ+7)) := by
  rw [map_sum]
  refine sum_le_sum fun i _ => ?_
  let U := progress V (fun j => Read.tapMod c (H j) 0 (b j)) i.val
  have ht : A.Typed c.J (a i) := fun x y h => ha i x y fun j _ => hb j h
  exact pad_prefix U hk (hd i) (b i) z (a i) (s i) (hb i) ht (hs i)
    (fun W x hx => htap W x (World.sees_sup.mp hx).1 i)
    (fun W x hx => ⟨hprior W x (World.sees_sup.mp hx).1 i,predict V hb ha hH hx⟩)
    (hm i)

end
end Erdos137.Scalar.Frame.Cold
