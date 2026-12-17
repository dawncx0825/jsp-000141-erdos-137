import UpChebRealMass
import Mathlib.Combinatorics.Pigeonhole

namespace Erdos137.PrimeSplit
open NumberField Finset Real
open scoped Classical
noncomputable section

theorem log_range {u : ℝ} {p : Nat.Primes}
    (hl : exp u < (p.val:ℝ)) (hu : (p.val:ℝ) ≤ exp u * 2) :
    u < log p.val ∧ log p.val < u + 1 := by
  have hp := (exp_pos _).trans hl
  rw [lt_log_iff_exp_lt hp,log_lt_iff_lt_exp hp,exp_add]
  exact ⟨hl, hu.trans_lt (mul_lt_mul_of_pos_left (by linarith [add_one_lt_exp one_ne_zero])
    (exp_pos u))⟩

private theorem spaced (T : Finset Nat.Primes) (ht : 2 ≤ T.card) :
    ∃ p ∈ T, ∃ q ∈ T, (T.card:ℝ) ≤ 2 * ((q.val:ℝ) - p.val) := by
  have hne : T.Nonempty := card_pos.mp (by omega)
  let f : Nat.Primes → ℕ := Subtype.val
  obtain ⟨p,hp,hl⟩ := T.exists_min_image f hne
  obtain ⟨q,hq,hu⟩ := T.exists_max_image f hne
  have hs : T.image f ⊆ Icc p.val q.val := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨hl r hr, hu r hr⟩
  have h := card_le_card hs
  have hi : Function.Injective f := fun _ _ e => Subtype.ext e
  rw [card_image_of_injective _ hi,Nat.card_Icc] at h
  refine ⟨p,hp,q,hq,?_⟩
  have he : T.card + 2*p.val ≤ 2*q.val := by omega
  have hh : (T.card:ℝ) + 2*p.val ≤ 2*q.val := by exact_mod_cast he
  linarith

theorem prime_pair (S : Finset Nat.Primes) {u : ℝ} (n : ℕ) (hn : 0 < n)
    (hS : ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u * 2)
    (hs : 2*n ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, (S.card:ℝ) ≤ 4 * exp u * n * (log q.val - log p.val) ∧
      n * (log q.val - log p.val) < 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let x := fun p : Nat.Primes => (n:ℝ) * (log p.val - u)
  let f := fun p => ⌊x p⌋₊
  have hx (p) (hp : p ∈ S) : 0 < x p ∧ x p < n := by
    obtain ⟨hl,hh⟩ := log_range (hS p hp).1 (hS p hp).2
    exact ⟨mul_pos hn' (sub_pos.mpr hl),
      mul_lt_of_lt_one_right hn' (by linarith)⟩
  have hmap : ∀ p ∈ S, f p ∈ range n := by
    intro p hp
    rw [mem_range]
    exact (Nat.floor_lt (hx p hp).1.le).mpr (hx p hp).2
  obtain ⟨k,_,hk⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (S.card:ℝ)/n) hmap (nonempty_range_iff.mpr hn.ne')
      (by rw [card_range,nsmul_eq_mul,mul_div_cancel₀ _ hn'.ne'])
  let T := S.filter fun p => f p = k
  have hT : (S.card:ℝ) ≤ T.card * (n:ℝ) := (div_le_iff₀ hn').mp hk
  have h2 : 2 ≤ T.card := by
    have ht : (2:ℝ)*n ≤ T.card * (n:ℝ) :=
      le_trans (by exact_mod_cast hs : (2:ℝ)*n ≤ S.card) hT
    exact_mod_cast (le_of_mul_le_mul_right ht hn')
  obtain ⟨p,hp,q,hq,hd⟩ := spaced T h2
  obtain ⟨hp,hpk⟩ := mem_filter.mp hp
  obtain ⟨hq,hqk⟩ := mem_filter.mp hq
  refine ⟨p,hp,q,hq,?_,?_⟩
  · have hq' := (exp_pos _).trans (hS q hq).1
    have hp' := (exp_pos _).trans (hS p hp).1
    have h := log_le_sub_one_of_pos (div_pos hp' hq')
    rw [log_div hp'.ne' hq'.ne'] at h
    have hd' := (le_div_iff₀ hq').mp (show log p.val - log q.val + 1 ≤
      (p.val:ℝ)/q.val by linarith)
    have hd'' : (T.card:ℝ) ≤ 2*q.val * (log q.val - log p.val) := by linarith
    have h0 : 0 ≤ log q.val - log p.val := sub_nonneg.mpr
      (log_le_log hp' (by linarith [Nat.cast_nonneg (α:=ℝ) T.card]))
    have hm := mul_le_mul_of_nonneg_right (hS q hq).2 h0
    have hf : (T.card:ℝ) ≤ 4 * exp u * (log q.val - log p.val) := by linarith
    exact hT.trans ((mul_le_mul_of_nonneg_right hf hn'.le).trans_eq (by ring))
  · have he : ⌊x q⌋₊ = ⌊x p⌋₊ := hqk.trans hpk.symm
    have h := Nat.lt_floor_add_one (x q)
    rw [he] at h
    have hf := Nat.floor_le (hx p hp).1.le
    unfold x at h hf
    linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.prime_pair
