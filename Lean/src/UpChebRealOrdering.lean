import UpChebRealSync

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section
variable {I : Type} {p : I → Nat.Primes} {ε B : ℝ} {S : Finset I}

theorem CanPlace.ordered (h : CanPlace S p ε B) (x : ℕ → I → ℝ) (gap : ℕ → ℝ) :
    ∃ t : ℕ → ℝ, gap 0 ≤ t 0 ∧ t 0 ≤ gap 0 + B ∧
      (∀ j, t j + gap (j+1) ≤ t (j+1) ∧ t (j+1) ≤ t j + gap (j+1) + B) ∧
      ∀ j, ∀ i ∈ S, Hits (log (p i).val) ε (t j-x j i) := by
  choose f hf hf' hh using (fun j a => h.next (x j) a)
  let t : ℕ → ℝ := Nat.rec (f 0 (gap 0)) fun j r => f (j+1) (r+gap (j+1))
  refine ⟨t,hf _ _,hf' _ _,fun j => ⟨hf _ _,hf' _ _⟩,?_⟩
  rintro (_|j)
  · exact hh _ _
  · exact hh _ _

theorem CanPlace.place (h : CanPlace S p ε B) (x : ℕ → I → ℝ)
    (d : ℝ) :
    ∃ t : ℕ → ℝ, (∀ j : ℕ, (j+1:ℝ)*d ≤ t j ∧ t j ≤ (j+1:ℝ)*(d+B)) ∧
      (∀ j k, j < k → t j + ((k:ℝ)-j)*d ≤ t k) ∧
      ∀ j, ∀ i ∈ S, Hits (log (p i).val) ε (t j-x j i) := by
  obtain ⟨t,hl,hu,hs,hh⟩ := h.ordered x (fun _ => d)
  refine ⟨t,?_,?_,hh⟩
  · intro j
    induction j with
    | zero => simpa using And.intro hl hu
    | succ j ih =>
      push_cast
      constructor <;> linarith [ih.1,ih.2,(hs j).1,(hs j).2]
  · intro j k hjk
    induction k with
    | zero => omega
    | succ k ih =>
      push_cast
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjk) with rfl|hlt
      · linarith [(hs j).1]
      · linarith [ih hlt,(hs k).1]

theorem phase_table (K I : Type) [Field K] [NumberField K] [Fintype I] :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ᶠ G : ℕ in atTop, ∀ (p₀ : Nat.Primes) (u : I → ℝ),
      (∀ i, (log G)^4 ≤ u i) → (∀ i, u i + 1 ≤ timing G) →
      ∃ p : I → Nat.Primes, (∀ i, p i ≠ p₀ ∧ Eligible K C (p i) ∧
        u i < log (p i).val ∧ log (p i).val < u i + 1) ∧
      ∀ x : ℕ → I → ℝ, ∃ t : ℕ → ℝ,
        (∀ j : ℕ, (j+1:ℝ)*(4*G) ≤ t j ∧
          t j ≤ (j+1:ℝ)*(4*G + exp ((b:ℝ)*(log G)^2))) ∧
        (∀ j k, j < k → t j + ((k:ℝ)-j)*(4*G) ≤ t k) ∧
        ∀ j i, Hits (log (p i).val) (eps G / 10) (t j-x j i) := by
  obtain ⟨C,b,hC,hs⟩ := simultaneous K I 2
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hs,eps_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/10 by norm_num))] with G hG he p₀ u hl hu
  obtain ⟨p,hp,h⟩ := hG p₀ u hl hu
  refine ⟨p,hp,?_⟩
  intro x
  obtain ⟨t,hb,hd,ht⟩ := h.place x (4*G)
  refine ⟨t,hb,hd,?_⟩
  intro j i
  obtain ⟨m,hm⟩ := ht j i (mem_univ _)
  refine ⟨m,hm.trans ?_⟩
  change eps G < 1/10 at he
  nlinarith [eps_pos G]

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.phase_table
