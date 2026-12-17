import UpJetGridSchedule

namespace Erdos137.PrimeSplit
open Finset Real Filter
open scoped Classical
noncomputable section
variable {N : ℕ} {I : Type} {p : I → Nat.Primes} {S : Finset I} {δ B : ℝ}

/-- Choose log frequencies in decreasing order. Before choosing one,
the higher frequencies are already fixed, so a late-time requirement
may depend on all old windows without a uniform threshold. -/
theorem CanPlace.backwards (h : CanPlace S p δ B) (req : Fin N → I → ℝ)
    (d : ℝ) (P : ∀ i : Fin N, ({j : Fin N // i < j} → ℝ) → ℝ → Prop)
    (hP : ∀ i y, ∀ᶠ θ : ℝ in atTop, P i y θ) :
    ∃ x : Fin N → ℝ, ∀ i,
      (∀ j, i < j → x i + d ≤ x j) ∧
      (∀ l ∈ S, Hits (log (p l).val) δ (x i - req i l)) ∧
      P i (fun j => x j.val) (-x i) := by
  have step : ∀ r : ℕ, r ≤ N →
      ∃ x : Fin N → ℝ, ∀ i : Fin N, N ≤ i.val + r →
        (∀ j, i < j → x i + d ≤ x j) ∧
        (∀ l ∈ S, Hits (log (p l).val) δ (x i - req i l)) ∧
        P i (fun j => x j.val) (-x i) := by
    intro r
    induction r with
    | zero =>
      intro _
      exact ⟨fun _ => 0, fun i hi => by omega⟩
    | succ r ih =>
      intro hr
      obtain ⟨x,hx⟩ := ih (by omega)
      let k : Fin N := ⟨N-r-1,by omega⟩
      have hk : k.val = N-r-1 := rfl
      have ha : ∀ᶠ θ : ℝ in atTop, ∀ j, d - x j ≤ θ :=
        eventually_all.mpr fun j => eventually_ge_atTop _
      obtain ⟨z,hz⟩ := eventually_atTop.mp ((hP k (fun j => x j.val)).and ha)
      obtain ⟨a,_,hu,hh⟩ := h.next (req k) (-z-B)
      obtain ⟨hp,ht⟩ := hz (-a) (by linarith only [hu])
      let y := Function.update x k a
      have ey (j : Fin N) (hj : k < j) : y j = x j := Function.update_of_ne hj.ne' _ _
      refine ⟨y,?_⟩
      intro i hi
      have hki : k ≤ i := by omega
      have eq : (fun j : {j : Fin N // i < j} => y j.val) = fun j => x j.val :=
        funext fun j => ey _ (hki.trans_lt j.property)
      rw [eq]
      rcases hki.eq_or_lt with hki | hki
      · subst i
        have he : y k = a := Function.update_self ..
        rw [he]
        refine ⟨?_,hh,hp⟩
        intro j hj
        rw [ey j hj]
        linarith only [ht j]
      have hx' := hx i (by omega)
      rw [ey i hki]
      refine ⟨?_,hx'.2⟩
      intro j hj
      rw [ey j (hki.trans hj)]
      exact hx'.1 j hj
  obtain ⟨x,hx⟩ := step N le_rfl
  exact ⟨x,fun i => hx i (by omega)⟩

/-- Finite choice of a successful position implies one fixed old
configuration works at unbounded times for that same position. -/
theorem CanPlace.fixed_past (h : CanPlace S p δ B) (req : Fin N → I → ℝ) (d : ℝ)
    {β : Type} [Finite β]
    (Good : ∀ i : Fin N, ({j : Fin N // i < j} → ℝ) → β → ℝ → Prop)
    (pick : ∀ x : Fin N → ℝ, (∀ i j, i < j → x i + d ≤ x j) →
      (∀ i, ∀ l ∈ S, Hits (log (p l).val) δ (x i - req i l)) →
      ∃ i b, Good i (fun j => x j.val) b (-x i)) :
    ∃ i y b, ∃ᶠ θ : ℝ in atTop, Good i y b θ := by
  by_contra hn
  have he (i) (y) (b) : ∀ᶠ θ : ℝ in atTop, ¬ Good i y b θ :=
    not_not.mp (fun hf => hn ⟨i,y,b,hf⟩)
  obtain ⟨x,hx⟩ := h.backwards req d (fun i y θ => ∀ b, ¬ Good i y b θ)
    (fun i y => eventually_all.mpr (he i y))
  obtain ⟨i,b,hg⟩ := pick x (fun i => (hx i).1) (fun i => (hx i).2.1)
  exact (hx i).2.2 b hg

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.CanPlace.backwards
#print axioms Erdos137.PrimeSplit.CanPlace.fixed_past
