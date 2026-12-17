import UpChebPriceSparse
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open Filter Real Finset NumberField Erdos137.Up Erdos137.Price
open NeutralSubstitution (logBand logBand_lo logBand_hi)
open scoped Topology Classical
noncomputable section

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {b : ℝ} (m : Mesh b) (V : Actual E) (σ : Gal(E/ℚ))
    {M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)

open NeutralSubstitution (prime_pos prime_log_pos)

omit [IsGalois ℚ E] in
theorem guard_sum {ι : Type} (s : Finset ι) (P : ι → Finset Nat.Primes) :
    (∑ p ∈ s.biUnion P, log p.val / p.val) ≤
      ∑ i ∈ s, ∑ p ∈ P i, log p.val / p.val := by
  let U := s.biUnion P
  have h (i : ι) (hi : i ∈ s) : (∑ p ∈ P i, log p.val / p.val) =
      ∑ p ∈ U, if p ∈ P i then log p.val / p.val else 0 := by
    rw [← sum_filter]
    exact sum_congr (Finset.ext fun p => (mem_filter.trans
      (and_iff_right_of_imp (fun hp => mem_biUnion.mpr ⟨i,hi,hp⟩))).symm) fun _ _ => rfl
  conv_rhs => rw [sum_congr rfl h,sum_comm]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  have h' : ∀ j ∈ s, (0:ℝ) ≤ if p ∈ P j then log p.val / p.val else 0 :=
    fun _ _ => ite_nonneg (div_pos (prime_log_pos p) (prime_pos p)).le le_rfl
  simpa only [ite_eq_left hp] using single_le_sum h' hi

omit [IsGalois ℚ E] in
theorem old_family (hpnt : PrimeEstimate.Result) (hb : 1 < b)
    {Q : FinPlace E → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ B : ℝ, ∀ {ι : Type} (s : Finset ι) (D : ι → Band), (∀ i ∈ s, B ≤ (D i).lo) →
    ∃ U : Finset (FinPlace E), (∀ v ∈ U, Q v) ∧ (∀ i ∈ s, covered U b (D i)) ∧
      weighted U (fun v => log v.resPrime.val / v.resPrime.val) ≤
        ∑ i ∈ s, ((D i).len + log b + 1) := by
  obtain ⟨C,hC⟩ := old_mertens hpnt hb
  have hbad : {v | ¬Q v}.Finite := hQ
  let M := hbad.toFinset.sup (fun v => v.resPrime.val)
  have hb' : 0 < b := zero_lt_one.trans hb
  refine ⟨max C ((M:ℝ)*b),fun {ι} s D hD => ?_⟩
  let P := s.biUnion fun i => oldPrimes b (D i)
  let U := P.biUnion fun p => pPlaces E p.val
  have h (v : FinPlace E) : v ∈ U ↔ v.resPrime ∈ P := by
    constructor
    · intro hv
      obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv
      have hh : v.resPrime = p := Subtype.ext (mem_pPlaces.mp hv)
      exact hh.symm ▸ hp
    exact fun hv => mem_biUnion.mpr ⟨v.resPrime,hv,mem_pPlaces.mpr rfl⟩
  refine ⟨U,fun v hv => ?_,fun i hi v hv => (h v).mpr (mem_biUnion.mpr ⟨i,hi,hv⟩),?_⟩
  · obtain ⟨i,hi,hp⟩ := mem_biUnion.mp ((h v).mp hv)
    have h₁ := (le_div_iff₀ hb').mpr ((le_max_right _ _).trans (hD i hi))
    have h₂ := (log_lt_log_iff (div_pos (D i).pos hb') (prime_pos _)).mp (mem_oldPrimes.mp hp).1
    by_contra hn
    have h₃ : v.resPrime.val ≤ M := le_sup (f:=fun v => v.resPrime.val)
      (hbad.mem_toFinset.mpr hn)
    exact (h₁.trans_lt h₂).not_ge (Nat.cast_le.mpr h₃)
  refine (old_weights U P (fun v => (h v).mp)).trans ?_
  exact (guard_sum s (fun i => oldPrimes b (D i))).trans
    (sum_le_sum fun i hi => hC _ ((le_max_left _ _).trans (hD i hi)))

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.old_family
