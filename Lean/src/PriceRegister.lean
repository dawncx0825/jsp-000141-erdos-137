import PriceOverlap
import PriceExchange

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
  (T : Frame L P b) (I : Sector) {D : Band} {U : ℝ}
  {A β : Type} [Fintype A] [Finite β] (V : A → Actual E) (d : ℕ) (X t : ℝ)
  (R : A → (β → b.alphabet E) →+ b.alphabet E)
  (N : ℕ) (a : ℕ → A) (k : ℕ → Branch E d)

structure Enumeration : Prop where
  pos : ∀ i < N, 0 < marks v d X t (V (a i)) (k i)
  inj : ∀ i < N, ∀ j < N, a i = a j → k i = k j → i = j
  onto : ∀ z c, 0 < marks v d X t (V z) c → ∃ i < N, a i = z ∧ k i = c

theorem enum_total (h : Enumeration v V d X t N a k) :
    totalMarked v d X t V = ∑ i ∈ range N, (marks v d X t (V (a i)) (k i) : ℝ) := by
  let g := fun z : A × Branch E d => marks v d X t (V z.1) z.2
  let S : Finset (A × Branch E d) := univ ×ˢ univ
  change (∑ z, ∑ c, (g (z,c) : ℝ)) = _
  rw [← sum_product']
  change (∑ x ∈ S, (g x : ℝ)) = _
  have he : (∑ x ∈ S, (g x : ℝ)) = ∑ x ∈ S.filter (fun x => 0 < g x), (g x : ℝ) := by
    exact (sum_subset (filter_subset _ S) fun x hx hn =>
      Nat.cast_eq_zero.mpr (Nat.eq_zero_of_not_pos fun hh => hn (mem_filter.mpr ⟨hx,hh⟩))).symm
  rw [he]
  symm
  refine sum_bij (fun i _ => (a i,k i)) ?_ ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨by simp [S],h.pos i (mem_range.mp hi)⟩
  · intro i hi j hj hx
    exact h.inj i (mem_range.mp hi) j (mem_range.mp hj) (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  · rintro ⟨z,c⟩ hc
    obtain ⟨i,hi,ha,hk⟩ := h.onto z c (mem_filter.mp hc).2
    exact ⟨i,mem_range.mpr hi,Prod.ext ha hk⟩
  · exact fun _ _ => rfl

theorem assembled_register (h : Enumeration v V d X t N a k) (D : Band) (U : ℝ) :
    slabJets T I (range N) (fun i => realSlot v (k i))
      (fun i => marks v d X t (V (a i)) (k i)) (fun _ => D) (fun i => R (a i)) U =
      (register v T I (Strip.rect b D U) d X t V).pull
        (fun _ => AddMonoidHom.pi R) := by
  simp only [slabJets,tupleJets,register,assembled,pull_finset_sup]
  apply le_antisymm
  · refine Finset.sup_le fun i hi => Finset.le_sup_of_le (mem_univ (a i)) ?_
    have hk : k i ∈ activeSet (marks v d X t (V (a i))) :=
      mem_filter.mpr ⟨mem_univ _,h.pos i (mem_range.mp hi)⟩
    refine Finset.le_sup_of_le hk ?_
    simp only [pull_pull]
    exact le_rfl
  · refine Finset.sup_le fun z _ => Finset.sup_le fun c hc => ?_
    obtain ⟨i,hi,rfl,rfl⟩ := h.onto z c (mem_filter.mp hc).2
    refine Finset.le_sup_of_le (mem_range.mpr hi) ?_
    simp only [pull_pull]
    exact le_rfl

include hm hg hu in
theorem listed_cap (h : Enumeration v V d X t N a k)
    (hr : Function.Surjective (AddMonoidHom.pi R))
    (hd : d ≤ b.shifts) (hs : (Strip.rect b D U).Simple)
    (hj : ∀ i c, 2 * marks v d X t (V i) c ≤ b.n)
    (hh : ∀ i, (Strip.rect b D U).High D (chargeAt hζ X (V i) v d t))
    (hf : (Strip.rect b D U).Flat D U) :
    (slabJets T I (range N) (fun i => realSlot v (k i))
      (fun i => marks v d X t (V (a i)) (k i)) (fun _ => D) (fun i => R (a i)) U).cap =
      (∑ i ∈ range N, (marks v d X t (V (a i)) (k i) : ℝ)*(D.len*U)) -
      D.width * ∑ i, chargeAt hζ X (V i) v d t := by
  rw [assembled_register v T I V d X t R N a k h,cap_pull _ _ (.of_forall fun _ => hr),
    register_cap hζ hm hg hu v T I _ V d X t hd hs hj hh,enum_total v V d X t N a k h,hf.area,
    sum_mul]

end
end Erdos137.Price
#print axioms Erdos137.Price.listed_cap
