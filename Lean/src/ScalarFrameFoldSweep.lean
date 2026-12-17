import ScalarFrameFoldCost
import ScalarFrameSweepAux
import ScalarFrameFoldBands

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {Z : Type} [Finite Z] [AddCommGroup Z] {d : ℝ}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {j : ℕ} {g : Strip b}

theorem priced_fold {α : Type} (S : Finset α) (m : α → ℕ) (f : α → Strip b)
    (hm : ∀ i ∈ S, m i ≤ b.shifts) (hj : j ≤ b.n)
    (hd' : (S : Set α).Pairwise fun i k => Disjoint (f i) (f k))
    (y : ModO K (p.val^j) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (Q : BProbe L I (fun _ => Z)) (hd : 0 ≤ d)
    (hs : g.Simple) (hg : ∀ i ∈ S, f i ≤ g) {A : BProbe L I T.X} (ha : A.cool d ≤ folded T I S m j f) :
    let base : Read L (fun _ => Env.atom I (ModO K (p.val^j) × Z)) :=
      Read.tap (up d) (fun _ => id)
    (base ⊔ (A.pull T.lit).read (fun _ x => modO _ (y x)) ⊔
      Q.read (fun _ => Prod.snd)).cost =
      base.cost + scale u I ((A.cool d).cap + (Q.cool d).cap) := by
  dsimp only
  have h := folded_lift T I S m j f hm hj hd' hs hg y hy ((Q.cool d).read (fun _ => id)) ha
  rw [read_second,cost_read_id,← cool_pull,sub_eq_iff_eq_add,← map_add] at h
  rw [← h,add_comm,← Read.cost_raise _ hd,raise_join _ _ hd,
    raise_cool _ _ hd,raise_cool _ _ hd]
  congr 1
  exact le_antisymm
    (sup_le le_sup_left (le_sup_right.trans le_sup_right))
    (sup_le le_sup_left (sup_le (le_sup_left.trans le_sup_left) le_sup_right))

variable {κ H : ℝ} {B : Band} (C : Chart b κ B H)
  {α β : Type} (U : Finset β) (m : β → ℕ) (E : β → Band)
  (S : β → Finset α) (σ : β → α → K →+* ℂ_[p]) (D : β → α → Band)
  (N : ℕ) (t : β → α → ℕ → ℝ)

def tower :=
  U.sup fun k => Shifted.allLayers T I C (S k) (σ k) (D k) (m k) N (t k)

theorem sweep_fold
    (hm : ∀ k ∈ U, m k ≤ b.shifts) (hn : 1 ≤ N) (hN : 2*N ≤ b.n)
    (hE : ∀ k ∈ U, E k ≤ B)
    (hD : ∀ k ∈ U, ∀ i ∈ S k, D k i ≤ E k)
    (ht : ∀ k ∈ U, ∀ i ∈ S k, ∀ j < N, 0 ≤ t k i j ∧ t k i j ≤ H)
    (hu : ‖(discr K : ℂ_[p])‖ = 1)
    (hs : (U : Set β).Pairwise fun k l => Disjoint (E k : Set ℝ) (E l : Set ℝ))
    (hd : ∀ k ∈ U, (S k : Set α).Pairwise fun i l => σ k i = σ k l →
      Disjoint (D k i : Set ℝ) (D k l : Set ℝ))
    (hd₀ : 0 ≤ d)
    (y : ModO K (p.val^N) × Z → 𝓞 K) (hy : ∀ x, modO _ (y x) = x.1)
    (Q : BProbe L I (fun _ => Z)) :
    let base : Read L (fun _ => Env.atom I (ModO K (p.val^N) × Z)) :=
      Read.tap (up d) (fun _ => id)
    let q := (tower T I C U m S σ D N t).pull T.lit
    base.cost + scale u I ((∑ k ∈ U, income (S k) (D k) N (t k) d) + (Q.cool d).cap) ≤
      (base ⊔ q.read (fun _ x => modO _ (y x)) ⊔
        Q.read (fun _ => Prod.snd)).cost := by
  dsimp only
  let f := fun k => C.rect (E k) H
  let A := fun k => Shifted.allLayers T I C (S k) (σ k) (D k) (m k) N (t k)
  have hs' : (U : Set β).Pairwise fun k l => Disjoint (f k) (f l) := by
    intro k hk l hl h
    exact (C.flat (hE k hk) C.height le_rfl).onBand.disjoint
      (C.flat (hE l hl) C.height le_rfl).onBand
      (Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp (hs hk hl h) (C.mem.mp h₁) (C.mem.mp h₂))
  have ha (k) (hk : k ∈ U) : (A k).cool d ≤ T.block I (m k) N (f k) :=
    Shifted.all_top T I C _ _ _ _ _ _ (hm k hk) hN (ht k hk) (hD k hk) d
  have hle : (tower T I C U m S σ D N t).cool d ≤ folded T I U m N f := by
    rw [tower,cool_finset_sup]
    exact Finset.sup_le fun k hk => Finset.le_sup_of_le
      (f:=fun i => T.block I (m i) N (f i)) hk (ha k hk)
  rw [priced_fold T I U m f hm (show N ≤ b.n by omega) hs' y hy Q hd₀ C.full
    (fun k hk => C.mono (hE k hk) C.height le_rfl) hle]
  refine add_le_add le_rfl ((scale_le u I).mpr (add_le_add ?_ le_rfl))
  rw [tower,cool_finset_sup,T.additive_split f _
    (fun i hi => (ha i hi).trans (T.block_le _ _ _ _)) hs']
  exact sum_le_sum fun k hk => Shifted.stack_lower T I C _ _ _ _ _ _
    (hm k hk) hN (fun i hi => (hD k hk i hi).trans (hE k hk))
    (ht k hk) hu (hd k hk) hn hd₀

end
end Erdos137.Scalar.Frame.Cold
