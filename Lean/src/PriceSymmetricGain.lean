import PriceSymmetricLayer
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets
open NumberField Finset Matrix Scalar
open scoped Classical Matrix
noncomputable section
variable {p : Nat.Primes} {K : Type} [Field K] [NumberField K] {P : Prism p K}
  {β : Type} [Fintype β] [DecidableEq β]
  {s : β → Jets.Slot p K} {k : β → ℕ} {A Y : β → Matrix (Fin 2) (Fin 2) P.R}
  {M : Matrix (Fin 2) (Fin 2) P.R} {t : β}

theorem stage_jump (k : β → ℕ) (t : β) (n h : ℕ) (l : β) (i : Fin (n+1)) :
    stageDepth k t n (h+1) l i = stageDepth k t n h l i ∨
      l=t ∧ ∃ j : Active n h, i=j.val ∧
        stageDepth k t n (h+1) l i = stageDepth k t n h l i + 1 := by
  by_cases hl : l=t
  · subst l
    by_cases hi : h < i.val
    · exact Or.inr ⟨rfl,⟨i,hi⟩,rfl,by simp [stageDepth];omega⟩
    exact Or.inl (by simp [stageDepth];omega)
  exact Or.inl (by simp [stageDepth,hl])

theorem stage_mass (k : β → ℕ) (t : β) (n h : ℕ) :
    depthSum (stageDepth k t n (h+1)) =
      depthSum (stageDepth k t n h) + Fintype.card (Active n h) := by
  have he (l) (i) : stageDepth k t n (h+1) l i = stageDepth k t n h l i +
      if l=t ∧ h < i.val then 1 else 0 := by
    unfold stageDepth
    by_cases hl : l=t <;> simp [hl] <;> try split_ifs <;> omega
  have hh : (∑ i : Fin (n+1), if h < i.val then 1 else 0) = Fintype.card (Active n h) := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,Fintype.card_subtype]
  simp only [depthSum,he,sum_add_distrib]
  congr 1
  rw [sum_eq_single t]
  · simpa using hh
  · intro l _ hl;simp [hl]
  simp

set_option maxHeartbeats 800000 in
theorem SymBook.gain (H : SymBook P s k A Y M t) (hs : Function.Injective s)
    (ha : P.ev (s t) (Y t 0 0) ≠ 0) (hd : P.ev (s t) (Y t 1 1) ≠ 0) (n h : ℕ) :
    DeckCharge s (fun l => rho n (A l)) (stageDepth k t n h) (stageDepth k t n (h+1))
      (P.w (s t) (symActive (Y t) n h).det) := by
  obtain ⟨lag,hl,hg⟩ := deck_gain s _ _ _ t (fun i : Active n h => i.val) hs _
    (H.stage n h) (symActive (Y t) n h) (symProject P n h) (H.stage_live ha hd _ _)
    (stage_jump k t n h) (H.stage_grade n h)
  refine ⟨lag,univ.sup (fun l => univ.sup (fun i => 2*(stageDepth k t n h l i+1))),hl,?_⟩
  intro ι μ L b T I D g ht hn he
  have hj (l) (i) : 2*(stageDepth k t n h l i + 1) ≤ b.n :=
    (le_sup_of_le (mem_univ l) (le_sup (f:=fun i => 2*(stageDepth k t n h l i+1))
      (mem_univ i))).trans hn
  rw [stage_mass,Nat.cast_add]
  linarith only [hg T I ht hj he]

def turnDepth (k : β → ℕ) (n : ℕ) (l : β) (i : Fin (n+1)) := k l * i.val

theorem SymBook.turn (H : SymBook P s k A Y M t) (hs : Function.Injective s)
    (ha : P.ev (s t) (Y t 0 0) ≠ 0) (hd : P.ev (s t) (Y t 1 1) ≠ 0) (n : ℕ) :
    DeckCharge s (fun l => rho n (A l)) (turnDepth k n)
      (turnDepth (fun l => k l + if l=t then 1 else 0) n)
      (∑ h ∈ range n, P.w (s t) (symActive (Y t) n h).det) := by
  have h₀ : stageDepth k t n 0 = turnDepth k n := by ext;simp [stageDepth,turnDepth]
  have h₁ : stageDepth k t n n = turnDepth (fun l => k l + if l=t then 1 else 0) n := by
    funext l i
    simp [stageDepth,turnDepth,min_eq_right (show i.val ≤ n by omega),add_mul,ite_mul]
  rw [← h₀,← h₁]
  exact deck_path _ _ _ (fun h _ => H.gain hs ha hd n h)

end
end Erdos137.Price
#print axioms Erdos137.Price.SymBook.turn
