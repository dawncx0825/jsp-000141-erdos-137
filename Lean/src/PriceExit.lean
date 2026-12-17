import PriceRescue
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {K E : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Field E] [NumberField E]
  [IsGalois ℚ E] [Algebra K E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime)
  (hg : IntermediateField.adjoin K ({ζ} : Set E) = ⊤) (hu : Up.good K M)
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β]
  (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β) (D : Band) (τ : α → ℝ)

def exitRegister :=
  univ.sup fun i => (assembled T I (activeSet (marks v r X t (V i))) (realSlot v)
    (marks v r X t (V i)) (Strip.rect b D (τ i))).pull (literalRow T (F i).toAddMonoidHom)

omit [IsGalois ℚ E] in
theorem exit_covers (i : α) (c : Branch E r) (hc : 0 < marks v r X t (V i) c) :
    rowJet T I (realSlot v c) (marks v r X t (V i) c) (Strip.rect b D (τ i)) (F i) ≤
      exitRegister v T I V r X t F D τ := by
  unfold exitRegister rowJet
  refine Finset.le_sup_of_le (mem_univ i) ?_
  exact pull_mono _ (Finset.le_sup (s:=activeSet (marks v r X t (V i)))
    (f:=fun c => T.jet I (realSlot v c) (marks v r X t (V i) c) (Strip.rect b D (τ i)))
    (mem_filter.mpr ⟨mem_univ _,hc⟩))

include hm hg hu in
theorem exit_price (hs : r ≤ b.shifts)
    (hj : ∀ i j, 2*marks v r X t (V i) j ≤ b.n)
    (hb : ∀ i, D.hi * τ i ≤ b.energy) (ht : ∀ i, 0 ≤ τ i)
    (hch : ∀ i, chargeAt hζ X (V i) v r t ≤ D.lo * τ i) :
    (exitRegister v T I V r X t F D τ).cap ≤
      returnMass r (fun j i => marks v r X t (V i) j) D τ -
        D.width * ∑ i, chargeAt hζ X (V i) v r t := by
  unfold exitRegister
  rw [returnMass,sum_comm,mul_sum,← sum_sub_distrib]
  refine (cap_finset_sup_le _ _).trans (sum_le_sum fun i _ => ?_)
  have hf := Strip.rect_flat (ht i) (hb i)
  have high : (Strip.rect b D (τ i)).High D (chargeAt hζ X (V i) v r t) := by
    refine ⟨hf.onBand,fun a h => ?_⟩
    rw [hf.of_mem h]
    exact (hch i).trans (mul_le_mul_of_nonneg_right h.1 (ht i))
  refine (cap_pull_le ..).trans_eq ?_
  rw [charge_cap I hζ hm hg hu v T X t (V i) hs (hj i) high,hf.area,sum_mul]

end
end Erdos137.Price
#print axioms Erdos137.Price.exit_price
