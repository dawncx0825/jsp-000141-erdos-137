import UpChebFull
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.FieldTheory.Finite.Basic
import OAI.NumberTheory.Transcendence.Arith.Place.Value

namespace Erdos137.PrimeSplit
open NumberField Filter Finset OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K}

theorem e_one (hu : v.abv (discr K) = 1) : v.e = 1 := by
  have h : ¬(v.resPrime.val:ℤ) ∣ discr K := by
    rw [← v.intCast_mem, ← v.abv_eq_one_iff]
    simpa using hu
  have hun := (not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp v.resPrime.property)).mp h
  exact hun.ramificationIdx_eq_one ⟨v.under_int.symm⟩

variable [IsGalois ℚ K]
open Polynomial in
private theorem card_fixed (L : Type) [Field L] [Fintype L] {p : ℕ}
    (hp : 1 < p) (hy : ∀ y : L, y ^ p = y) : Nat.card L ≤ p := by
  have he := card_le_degree_of_subset_roots (R := L) (p := X ^ p - X)
    (Z := univ) fun y _ => by
      rw [mem_roots', IsRoot, eval_sub, eval_pow, eval_X, hy, sub_self]
      exact ⟨FiniteField.X_pow_card_sub_X_ne_zero L hp, rfl⟩
  rwa [card_univ, ← Nat.card_eq_fintype_card, FiniteField.X_pow_card_sub_X_natDegree_eq L hp] at he

theorem f_one (hf : frob v = 1) : v.f = 1 := by
  let L := 𝓞 K ⧸ v.asIdeal
  let : Field L := Ideal.Quotient.field _
  have hx (x : 𝓞 K) : x - x ^ v.resPrime.val ∈ v.asIdeal :=
    (v.abv_lt_one_iff _).mp (by simpa [hf] using frob_spec v x)
  have hy (y : L) : y ^ v.resPrime.val = y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow]
    exact (Ideal.Quotient.eq.mpr (hx x)).symm
  have hc : Nat.card L = v.resPrime.val ^ v.f :=
    (Ideal.absNorm_apply _).symm.trans v.absNorm_eq
  let := Nat.finite_of_card_ne_zero (show Nat.card L ≠ 0 by
    rw [hc]; exact pow_ne_zero _ v.resPrime.property.ne_zero)
  let := Fintype.ofFinite L
  have hp := v.resPrime.property.one_lt
  have he := card_fixed L hp hy
  rw [hc] at he
  have hf' := v.f_pos
  by_contra hn
  exact he.not_gt (by simpa using Nat.pow_lt_pow_right hp (show 1 < v.f by omega))

open Real
theorem fixed_block (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {c : ℝ} (hc : 1 < c) :
    ∀ᶠ s : ℝ in atTop, ∃ v : FinPlace K, frob v = 1 ∧
      s < (v.resPrime.val:ℝ) ∧ (v.resPrime.val:ℝ) ≤ s * c := by
  have h := block_limit zero_lt_one hc.le (distribution K 1)
  have hpos : 0 < 1 / (Fintype.card Gal(K/ℚ) : ℝ) * (c-1) :=
    mul_pos (by positivity) (by linarith)
  filter_upwards [h.eventually (lt_mem_nhds hpos),eventually_ge_atTop 0] with s hs hs0
  by_contra hn
  have hz : (∑ p ∈ block 1 c s, share (1 : Gal(K/ℚ)) p * log p.val) = 0 := by
    refine sum_eq_zero fun p hp => mul_eq_zero.mpr (.inl ?_)
    obtain ⟨hl,hu⟩ := (mem_block p hs0 zero_le_one (zero_le_one.trans hc.le)).mp hp
    rw [mul_one] at hl
    refine sum_eq_zero fun v hv => ?_
    have hne : frob v ≠ 1 := by
      intro hv'
      exact hn ⟨v,hv',by rwa [mem_pPlaces.mp hv], by rwa [mem_pPlaces.mp hv]⟩
    simp [hne]
  change 0 < (∑ p ∈ block 1 c s, share (1 : Gal(K/ℚ)) p * log p.val) / s at hs
  simp [hz] at hs

theorem fixed_log_window (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (N : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ u : ℝ in atTop, ∃ v : FinPlace K, v.abv (discr K) = 1 ∧ v.e = 1 ∧
      v.f = 1 ∧ N < v.resPrime.val ∧ u < log v.resPrime.val ∧
        log v.resPrime.val ≤ u + ξ := by
  have h : ∀ᶠ v : FinPlace K in cofinite, v.abv (discr K) = 1 :=
    Place.eventually_iff_fin.mp (Place.eventually_one
      (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  obtain ⟨M,hM⟩ := ((eventually_cofinite.mp h).image (fun v => v.resPrime.val)).bddAbove
  filter_upwards [tendsto_exp_atTop.eventually (fixed_block K (one_lt_exp_iff.mpr hξ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop ((max N M:ℕ):ℝ))] with u hu hm
  obtain ⟨v,hv,hl,hr⟩ := hu
  have hne : max N M < v.resPrime.val := by exact_mod_cast hm.trans_lt hl
  have hu : v.abv (discr K) = 1 :=
    of_not_not fun he => (lt_of_le_of_lt (le_max_right _ _) hne).not_ge (hM ⟨v,he,rfl⟩)
  have hp : 0 < (v.resPrime.val:ℝ) := (exp_pos _).trans hl
  exact ⟨v,hu,e_one hu,f_one hv,(le_max_left _ _).trans_lt hne,
    (lt_log_iff_exp_lt hp).mpr hl, (log_le_iff_le_exp hp).mpr (by rwa [exp_add])⟩

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.fixed_log_window
