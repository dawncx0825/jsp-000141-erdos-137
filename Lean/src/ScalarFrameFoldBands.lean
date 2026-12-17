import ScalarFrameSweep

/- Simultaneous lower bound for all layers of each slot. Different
layers may have different depths, including ties and zeroes.
Extends OpenAI math d8a83e95, JetBounds/Sweep.lean (Apache 2.0). -/
namespace Erdos137.Scalar.Frame.Cold.Shifted
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α : Type} (S : Finset α) (σ : α → K →+* ℂ_[p]) (D : α → Band)
  (m N : ℕ) (t : α → ℕ → ℝ)

def bandLayers (i : α) :=
  stack T I (m,σ i) N (fun j => C.rect (D i) (t i j))

def allLayers :=
  S.sup (bandLayers T I C σ D m N t)

variable (hm : m ≤ b.shifts) (hN : 2*N ≤ b.n) (hD : ∀ i ∈ S, D i ≤ B)
  (ht : ∀ i ∈ S, ∀ j < N, 0 ≤ t i j ∧ t i j ≤ H)
  (hu : ‖(discr K : ℂ_[p])‖ = 1)
  (hd : (S : Set α).Pairwise fun i k => σ i = σ k →
    Disjoint (D i : Set ℝ) (D k : Set ℝ))

include hm hN ht in
theorem layer_top (i : α) (hi : i ∈ S) :
    bandLayers T I C σ D m N t i ≤ T.jet I (m,σ i) N (C.rect (D i) H) :=
  stack_le T I hm hN fun j hj =>
    C.mono le_rfl (ht i hi j hj).1 (ht i hi j hj).2

include hm hN ht in
theorem all_top {E : Band} (hE : ∀ i ∈ S, D i ≤ E) (d : ℝ) :
    (allLayers T I C S σ D m N t).cool d ≤ T.block I m N (C.rect E H) := by
  apply (cool_le _ _).trans
  refine Finset.sup_le fun i hi => (layer_top T I C S σ D m N t hm hN ht i hi).trans ?_
  exact (T.jet_le_block _ _ _ _).trans (T.block_mono I m N (C.mono (hE i hi) C.height le_rfl))

include hm hN ht hD hu hd in
theorem stack_lower (hn : 1 ≤ N) {d : ℝ} (hd₀ : 0 ≤ d) :
    income S D N t d ≤ ((allLayers T I C S σ D m N t).cool d).cap := by
  have ha (i : α) (hi : i ∈ S) :
      (bandLayers T I C σ D m N t i).cool d ≤ T.jet I (m,σ i) N (C.rect (D i) H) :=
    (cool_le _ _).trans (layer_top T I C S σ D m N t hm hN ht i hi)
  have hb : (S : Set α).Pairwise fun i k => σ i = σ k →
      Disjoint (C.rect (D i) H) (C.rect (D k) H) := by
    intro i hi k hk hik he
    exact (C.flat (hD i hi) C.height le_rfl).onBand.disjoint
      (C.flat (hD k hk) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (hd hi hk hik he) (C.mem.mp h₁) (C.mem.mp h₂))
  rw [allLayers,cool_finset_sup,slot_sum T I hu hm hn hN σ
    (fun i => C.rect (D i) H) _ ha hb]
  refine sum_le_sum fun i hi => ?_
  have h := stack_cap T I (s:=(m,σ i)) hm (N:=N) (by omega)
    (fun j => C.rect (D i) (t i j)) hd₀
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun j hj => (C.area_cool (hD i hi) (ht i hi j (mem_range.mp hj)).1
    (ht i hi j (mem_range.mp hj)).2 hd₀).symm

end
end Erdos137.Scalar.Frame.Cold.Shifted
