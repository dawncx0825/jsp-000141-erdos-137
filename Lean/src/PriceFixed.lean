import PriceSummed

namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Jets Finset
open scoped Classical
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {E : Type} [Field E] [NumberField E]
  (v : FinPlace E) {b : Budget v.resPrime} {P : Prism v.resPrime E}
  (T : Frame L P b) (I : Sector)
  {α β : Type} [Fintype α] [Fintype β]
  (V : α → Actual E) (r : ℕ) (X t : ℝ)
  (F : α → Form (b.alphabet E) β)

def positiveSet := (univ : Finset (α × Branch E r)).filter
    (fun j => 0 < marks v r X t (V j.1) j.2)

theorem positive_register (D : Band) (U : ℝ) :
    slabJets T I (positiveSet v V r X t) (fun j => realSlot v j.2)
      (fun j => marks v r X t (V j.1) j.2) (fun _ => D)
      (fun j => (F j.1).toAddMonoidHom) U = actualRegister v T I V r X t F D U := by
  simp only [actualRegister,slabJets,tupleJets,register,assembled,pull_finset_sup]
  apply le_antisymm
  · refine Finset.sup_le fun j hj => Finset.le_sup_of_le (mem_univ j.1) ?_
    have hm : j.2 ∈ activeSet (marks v r X t (V j.1)) :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    refine Finset.le_sup_of_le hm ?_
    simp only [pull_pull]
    exact le_rfl
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j hj => ?_
    have hm : (i,j) ∈ positiveSet v V r X t :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    refine Finset.le_sup_of_le hm ?_
    simp only [pull_pull]
    exact le_rfl

theorem fixed_register {D : Band} {U H : ℝ} {e l : ℕ} (n : ℕ) (hn : n ≠ 0)
    (hU : 0 ≤ U) (hH : U ≤ H) (hs : r ≤ b.shifts)
    (hj : ∀ i j, 2*marks v r X t (V i) j ≤ b.n) (hb : D.hi * H ≤ b.energy)
    (hg : ∀ i j, marks v r X t (V i) j * (natDepth v.resPrime n /
      (v.resPrime.val:ℝ)^j.1.val) ≤ D.lo * (H-U))
    (hl : ∀ j ≤ r, D.hi * U ≤ e * threshold v.resPrime j)
    (he : ∀ i j, e*marks v r X t (V i) j ≤ l) (hd : l ≤ b.n)
    (A : BProbe L I (fun _ => β → b.alphabet E)) :
    let J := actualRegister v T I V r X t F D
    ∃ Q : BProbe L I (fun _ => β → ModO E (v.resPrime.val ^ l)), Q.Ceil U ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ (J H).pull (scaleTuple n) ∧
      Q.pull (FlagOverlap.lower (pow_dvd_pow v.resPrime.val hd)) ≤ A ∧
      Q.cap = (J U).cap - (J U).defect A := by
  have h := fixed_overlap T I (positiveSet v V r X t) (fun j => realSlot v j.2)
    (fun j => marks v r X t (V j.1) j.2) (fun _ => D) (fun j => (F j.1).toAddMonoidHom)
    n hn hU hH (fun j _ => (Nat.le_of_lt_succ j.2.1.isLt).trans hs) (fun j _ => hj j.1 j.2)
    (fun _ hj => (mem_filter.mp hj).2) (fun _ _ => hb) (fun j _ => hg j.1 j.2)
    (fun j _ => hl _ (Nat.le_of_lt_succ j.2.1.isLt)) (fun j _ => he j.1 j.2) hd A
  simp only [positive_register] at h
  exact h
end
end Erdos137.Price
#print axioms Erdos137.Price.fixed_register
