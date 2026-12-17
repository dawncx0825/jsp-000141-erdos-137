import PricePrism

namespace Erdos137.Price
open NumberField Real Finset Erdos137.Scalar
open OAI.NumberTheory.Beal.Jets
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [Nonempty I]

/-- Build a path of integral increases. -/
theorem fill_path (a b : I → ℕ) (h : ∀ i, a i ≤ b i) :
    ∃ (r : ℕ) (m : ℕ → I → ℕ) (k : ℕ → I), m 0 = a ∧ m r = b ∧
      ∀ s < r, ∀ i, m (s+1) i = m s i + if i = k s then 1 else 0 := by
  suffices hs : ∀ n : ℕ, (∑ i, b i) = n →
      ∃ (r : ℕ) (m : ℕ → I → ℕ) (k : ℕ → I), m 0 = a ∧ m r = b ∧
        ∀ s < r, ∀ i, m (s+1) i = m s i + if i = k s then 1 else 0 from hs _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing b with
  | h n ih =>
    intro hn
    by_cases he : ∀ i, b i ≤ a i
    · exact ⟨0,fun _ => a,fun _ => Classical.ofNonempty,rfl,
        funext fun i => le_antisymm (h i) (he i),fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    obtain ⟨j,hj⟩ := not_forall.mp he
    let c := fun i => b i - if i = j then 1 else 0
    have hc (i) : a i ≤ c i := by
      by_cases hij : i = j
      · subst i; simp [c]; omega
      · simpa [c,hij] using h i
    have hn' : ∑ i, c i < n := by
      rw [← hn]
      exact sum_lt_sum (fun i _ => Nat.sub_le ..)
        ⟨j,mem_univ j,by simp [c]; omega⟩
    obtain ⟨r,m,k,hm,hr,hs⟩ := ih _ hn' c hc rfl
    refine ⟨r+1,fun s => if s ≤ r then m s else b,fun s => if s < r then k s else j,
      by simpa using hm,by simp,?_⟩
    intro s hsr i
    rcases (Nat.lt_succ_iff.mp hsr).eq_or_lt with he' | ht
    · subst s
      simp only [Nat.not_succ_le_self,ite_false,le_refl,ite_true,lt_self_iff_false,hr,c]
      by_cases hij : i = j
      · subst i; simp; omega
      simp [hij]
    · simp only [ite_eq_left ht,ite_eq_left ht.le,ite_eq_left (Nat.succ_le_of_lt ht)]
      exact hs s ht i

variable {p : Nat.Primes} {E : Type} [Field E] [NumberField E]
  (P : Prism p E) (f : I → Slot p E)

def accrued (m : I → ℕ) (i : I) : P.R :=
  ∏ j ∈ univ.erase i, P.eta (f j) ^ m j

omit [Nonempty I] in
theorem accrued_live (hf : Function.Injective f) (m : I → ℕ) (i : I) :
    P.ev (f i) (accrued P f m i) ≠ 0 := by
  rw [accrued,map_prod]
  refine prod_ne_zero_iff.mpr fun j hj => ?_
  rw [map_pow]
  exact pow_ne_zero _ (P.ev_eta_ne (fun e => (mem_erase.mp hj).1 (hf e).symm))

omit [Nonempty I] in
theorem accrued_price (hf : Function.Injective f) (m : I → ℕ) (i : I) :
    P.w (f i) (accrued P f m i) = ∑ j, P.w (f i) (P.eta (f j)) * (m j:ℝ) := by
  have hn := accrued_live P f hf m i
  rw [accrued,map_prod,prod_ne_zero_iff] at hn
  rw [accrued,P.w_prod _ _ _ hn,sum_erase_eq_sub (mem_univ i)]
  simp only [Prism.w_pow]
  have hz : P.w (f i) (P.eta (f i)) = 0 := by simp [Prism.w]
  rw [hz,mul_zero,sub_zero]
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem priced_path (hf : Function.Injective f) (a b : I → ℕ)
    (h : ∀ i, a i ≤ b i) :
    ∃ (r : ℕ) (m : ℕ → I → ℕ) (k : ℕ → I), m 0 = a ∧ m r = b ∧
      (∀ s < r, ∀ i, m (s+1) i = m s i + if i = k s then 1 else 0) ∧
      (∑ s ∈ range r, P.w (f (k s)) (accrued P f (m s) (k s))) =
        contact (fun i j => P.w (f i) (P.eta (f j))) (fun i => (b i:ℝ)) -
          contact (fun i j => P.w (f i) (P.eta (f j))) (fun i => (a i:ℝ)) := by
  obtain ⟨r,m,k,h₀,hr,hs⟩ := fill_path a b h
  refine ⟨r,m,k,h₀,hr,hs,?_⟩
  have hm (s : ℕ) (hs' : s < r) : (fun i => (m (s+1) i:ℝ)) =
      (fun i => (m s i:ℝ)) + Pi.single (k s) 1 := by
    funext i
    rw [hs s hs' i,Nat.cast_add,Pi.add_apply]
    by_cases he : i = k s <;> simp [he]
  have he := contact_path (κ:=fun i j => P.w (f i) (P.eta (f j)))
    (fun i j => prism_swap P _ _) (fun i => by simp [Prism.w]) r
    (fun s i => (m s i:ℝ)) k hm
  simp only [accrued_price P f hf]
  simpa only [h₀,hr] using he

end
end Erdos137.Price
#print axioms Erdos137.Price.priced_path
