import ScalarFrameFoldScale

namespace Erdos137.Scalar.Frame.Cold
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Price
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {b : Budget p} {P : Prism p K}
  (T : Jets.Frame L P b) (I : Sector) {α : Type} (S : Finset α)
  (m : α → ℕ) (j : ℕ) (g : α → Strip b)
  (hm : ∀ i ∈ S, m i ≤ b.shifts) (hj : j ≤ b.n)
  (hd : (S : Set α).Pairwise fun i k => Disjoint (g i) (g k))

def folded := S.sup fun i => T.block I (m i) j (g i)

include hm in
theorem folded_small {G : Strip b} (hg : ∀ i ∈ S, g i ≤ G) :
    folded T I S m j (fun i => shrink (g i)) ≤ T.block I 0 j G := by
  refine Finset.sup_le fun i hi => ?_
  rw [small_block T I (hm i hi)]
  exact T.block_mono _ _ _ ((shrink_le _).trans (hg i hi))

include hm hj hd in
theorem folded_cap :
    (folded T I S m j (fun i => shrink (g i))).cap =
      ratio b * (folded T I S m j g).cap := by
  have hd' : (S : Set α).Pairwise fun i k => Disjoint (shrink (g i)) (shrink (g k)) :=
    fun i hi k hk h => (hd hi hk h).mono (shrink_le _) (shrink_le _)
  rw [folded,folded,T.additive_split (fun i => shrink (g i)) _
    (fun _ _ => T.block_le _ _ _ _) hd',T.additive_split g _
    (fun _ _ => T.block_le _ _ _ _) hd,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [block_capacity T I (hm i hi) hj,block_capacity T I (hm i hi) hj,shrink_area]
  ring

theorem folded_interp {Y : ι → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (y : ∀ i, Y i → T.X i) :
    Read.Interp (ratio b) ⊥ ((folded T I S m j g).read y)
      ((folded T I S m j (fun i => shrink (g i))).read y) := by
  have h (i : α) :
      Read.Interp (ratio b) (⊥ : Read L (fun i => Env.atom I (Y i)))
        ((T.block I (m i) j (g i)).read y)
        ((T.block I (m i) j (shrink (g i))).read y) := by
    have hc : Curved (T.block I (m i) j) := Curved.pull (T.interp_F I) _
    have he : Read.Interp (ratio b) ((T.block I (m i) j ⊥).read y)
        ((T.block I (m i) j (g i)).read y)
        ((T.block I (m i) j (shrink (g i))).read y) := hc (shrink_chord (g i)) y
    rw [Jets.Frame.block_bot, read_bot] at he
    exact he
  rw [folded,folded,read_finset_sup,read_finset_sup]
  simpa only [Finset.sup_bot] using
    Read.interp_finset_sup (d:=S) (R₀:=fun _ => ⊥)
      (R₁:=fun i => (T.block I (m i) j (g i)).read y)
      (Rm:=fun i => (T.block I (m i) j (shrink (g i))).read y) (fun i _ => h i)

end
end Erdos137.Scalar.Frame.Cold
