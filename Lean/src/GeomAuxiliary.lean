import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Analysis.SpecificLimits.Basic

/-! P §A5. The finite set of auxiliary places is chosen before
the degree n. A large denominator is spread over these places,
each contributing at most εn to the negative local logarithm. -/
namespace Erdos137.Relative.Newton
open OAI.NumberTheory.Transcendence.Arith Finset NumberField Real Filter
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem auxiliary (S : Finset (FinPlace K)) (R : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ V : Finset (FinPlace K), Disjoint S V ∧
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, m ≠ 0 ∧ R*n ≤ log m ∧
        (∀ v : FinPlace K, v ∉ V → v.abv m = 1) ∧
        (∀ v : FinPlace K, -log (v.abv m) ≤ ε*n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*R/ε)
  have hc := (div_lt_iff₀ he).mp hk
  have hi : (↑(S.image FinPlace.resPrime) : Set Nat.Primes)ᶜ.Infinite :=
    Set.infinite_of_finite_compl (by rw [compl_compl]; exact Finset.finite_toSet _)
  obtain ⟨P,hP,hcard⟩ := hi.exists_subset_card_eq k
  let V := P.biUnion fun p => (FinPlace.finite_resPrime K p.val).toFinset
  have hV (v : FinPlace K) : v ∈ V ↔ v.resPrime ∈ P := by
    simp only [V,mem_biUnion,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
    exact ⟨fun ⟨p,hp,h⟩ => (Subtype.ext h : v.resPrime = p).symm ▸ hp,
      fun h => ⟨v.resPrime,h,rfl⟩⟩
  refine ⟨V,disjoint_left.mpr (fun v hs hv => hP ((hV v).mp hv) (mem_image_of_mem _ hs)),?_⟩
  have hp (p : Nat.Primes) : 0 < log p.val := log_pos (by exact_mod_cast p.property.one_lt)
  have hl : ∀ᶠ n : ℕ in atTop, ∀ p : P, 2*log p.val.val ≤ ε*n := by
    refine eventually_all.mpr fun p => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2*log p.val.val/ε))] with n hn
    exact (div_le_iff₀' he).mp hn
  filter_upwards [hl] with n hn
  let a (p : Nat.Primes) := ⌊ε*n/log p.val⌋₊
  have h1 (p : Nat.Primes) : (a p:ℝ)*log p.val ≤ ε*n :=
    (le_div_iff₀ (hp p)).mp (Nat.floor_le (div_nonneg (by positivity) (hp p).le))
  have h2 (p : Nat.Primes) (h : p ∈ P) : ε*n/2 ≤ (a p:ℝ)*log p.val := by
    have h' := (div_lt_iff₀ (hp p)).mp (Nat.lt_floor_add_one (ε*n/log p.val))
    unfold a
    linarith [hn ⟨p,h⟩]
  let m := ∏ p ∈ P, p.val ^ a p
  have hm (p : Nat.Primes) : p.val ≠ 0 := p.property.ne_zero
  have hv (v : FinPlace K) : v.abv m =
      if v.resPrime ∈ P then ((v.resPrime.val:ℝ)⁻¹)^a v.resPrime else 1 := by
    unfold m
    rw [Nat.cast_prod,map_prod]
    simp only [Nat.cast_pow,map_pow]
    have hone (p : Nat.Primes) (h : p ≠ v.resPrime) : v.abv p.val = 1 := by
      simpa using (v.abv_eq_one_iff (p.val : 𝓞 K)).mpr (by
        rw [v.prime_mem_iff _ p.property]
        exact fun h' => h (Subtype.ext h'.symm))
    split
    · rename_i h
      rw [prod_eq_single_of_mem v.resPrime h (by
        intro b _ hb; rw [hone b hb,one_pow]),v.abv_resPrime]
    · rename_i h
      exact prod_eq_one fun p hp' => by
        rw [hone p (fun heq => h (heq ▸ hp')),one_pow]
  refine ⟨m,prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (hm p)),?_,?_,?_⟩
  · unfold m
    rw [Nat.cast_prod,log_prod (fun p _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hm p)))]
    simp only [Nat.cast_pow,log_pow]
    refine le_trans ?_ (sum_le_sum h2)
    rw [sum_const,nsmul_eq_mul,hcard]
    linarith only [mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg (α:=ℝ) n)]
  · intro v h
    rw [hv,ite_eq_right (mt (hV v).mpr h)]
  · intro v
    rw [hv]
    split
    · rw [log_pow,log_inv,mul_neg,neg_neg]
      exact h1 _
    · rw [log_one,neg_zero]
      positivity

end
end Erdos137.Relative.Newton
#print axioms Erdos137.Relative.Newton.auxiliary
