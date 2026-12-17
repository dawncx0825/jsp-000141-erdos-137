import PriceLeafAtlas
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open scoped Classical
noncomputable section
variable {E Y : Type} [Field E] [NumberField E] [Finite Y] [Nonempty Y]
  {A : Env Y} {I : Sector} {x : Y → 𝓞 E} (hx : A.Typed I x)
  {X : ℝ} (v : FinPlace E) (a : Mesh X) (m : Mesh v.resPrime.val) {r : ℕ}
  (hm : ∀ z ∈ anchors a r v.resPrime.val, 1 ≤ z → z < v.resPrime.val → z ∈ m.s)
  (V : Actual E) (hk : ∀ σ, knots 1 X (V σ) ⊆ a.s)
  (τ : ↥m.s → ℝ) (ht : ∀ l, τ l ∈ Set.Ioo (1/(m.band l).hi) (1/(m.band l).lo))
  {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (H : ℝ)

def leafWindows : Test E A :=
  ∑ σ, ∑ i ∈ a.active V σ, Test.win (Win.marker I (fun y => σ • x y) (hx.post (fun z => σ • z)))
    ((a.band i).scale (c*κ) (mul_pos hc hκ)) H

def leafBands (r : ℕ) : Test E A :=
  ∑ l, typedWindows hx ((m.band l).scale c hc) H (activeSet (marks v r X (τ l) V)) v hκ

include hm hk ht in
theorem leaf_read [Profiles] (hd : Nat.log v.resPrime.val ⌊X⌋₊ ≤ r) (L : ScaledModel v κ) :
    (leafWindows hx a V hκ hc H).read L ≤ (leafBands (X:=X) hx v m V τ hκ hc H r).read L := by
  refine Read.le_iff.mpr fun W y hy => ?_
  have ha := hy.assigns
  simp only [leafWindows,leafBands,typedWindows,Test.read_sum,World.sees_finset_sup,
    Test.read_win,Win.sees_read,ha,true_and,Win.slope_one (w:=Win.marker _ _ _) rfl,
    Band.lid_zero,mem_univ,forall_true_left] at hy ⊢
  intro σ i hi
  refine realizes_cover _ (leafStrip v m hκ hc) (leaf_atlas v a m hm V hk τ ht hκ hc σ hd i hi) ?_
  intro j hj
  exact hy j.2 (j.1,σ) (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
end
end Erdos137.Price
#print axioms Erdos137.Price.leaf_read
