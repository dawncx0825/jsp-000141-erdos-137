import UpChebRealPools
namespace Erdos137.PrimeSplit
open NumberField Finset Real
open scoped Classical Topology
noncomputable section

theorem shared_index {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β}
    (f : α → β) (hf : ∀ p ∈ S, f p ∈ T) (ht : T.Nonempty) :
    ∃ b ∈ T, (S.card:ℝ) ≤ T.card * ((S.filter (fun x => f x = b)).card:ℝ) := by
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  obtain ⟨b,hb,h⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (S.card:ℝ)/T.card) hf ht
      (by rw [nsmul_eq_mul,mul_div_cancel₀ _ ht'.ne'])
  exact ⟨b,hb, by rw [mul_comm]; exact (div_le_iff₀ ht').mp h⟩

private theorem log_spread {S : Finset Nat.Primes} {u : ℝ}
    (h : ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u*2) (hs : 2 ≤ S.card) :
    ∃ p ∈ S, ∃ q ∈ S, 0 ≤ log q.val - log p.val ∧
      (S.card:ℝ) ≤ 4*exp u*(log q.val - log p.val) := by
  obtain ⟨p,hp,q,hq,hl,_⟩ := prime_pair S 1 (by decide) h (by simpa)
  rw [Nat.cast_one,mul_one] at hl
  exact ⟨p,hp,q,hq,nonneg_of_mul_nonneg_right
    ((Nat.cast_nonneg _).trans hl) (by positivity),hl⟩

private theorem colliding {u h δ : ℝ} (hu : 1 ≤ u) (hh : 1 ≤ h)
    {k : ℕ} (hk : 1 ≤ k) {m : ℤ} {p q : Nat.Primes}
    (hp : u < log p.val ∧ log p.val < u+1)
    (hq : u < log q.val ∧ log q.val < u+1)
    (hd : 0 ≤ log q.val - log p.val)
    (h₁ : |k*h/log p.val-m| < δ) (h₂ : |k*h/log q.val-m| < δ) :
    h * (log q.val - log p.val) ≤ 2*δ*(u+1)^2 := by
  have hp' := zero_lt_one.trans_le (hu.trans hp.1.le)
  have hq' := zero_lt_one.trans_le (hu.trans hq.1.le)
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) h₁
  have ha : k*h/log p.val - k*h/log q.val < 2*δ := by
    linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]
  rw [div_sub_div _ _ hp'.ne' hq'.ne',div_lt_iff₀ (by positivity)] at ha
  calc
    _ ≤ (k:ℝ) * (h * (log q.val - log p.val)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) hd) (by exact_mod_cast hk)
    _ ≤ 2*δ*(log p.val*log q.val) := by linarith
    _ ≤ _ := by rw [sq]; gcongr <;> linarith

private theorem index_mem {u h δ : ℝ} (hu : 1 ≤ u) (hh : 1 ≤ h) (hd : δ ≤ 1)
    {n k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) {m : ℤ} {p : Nat.Primes} (hp : u < log p.val)
    (h₁ : |k*h/log p.val-m| < δ) :
    (k,m.toNat) ∈ Icc (1:ℕ) n ×ˢ range (⌈n*h⌉₊ + 1) ∧ (m.toNat:ℤ) = m := by
  have hp' : 1 ≤ log p.val := by linarith
  have hh' : 0 < h := by linarith
  have hra : k*h/log p.val ≤ n*h :=
    (div_le_self (by positivity) hp').trans (by gcongr)
  have hpo : 0 ≤ k*h/log p.val := div_nonneg (by positivity) (by linarith)
  have hn' : (-1:ℝ) < m := by linarith [(abs_lt.mp h₁).2]
  have hn'' : (0:ℤ) ≤ m := by
    have : (-1:ℤ) < m := by exact_mod_cast hn'
    omega
  have hmn : (m:ℝ) < (⌈n*h⌉₊:ℝ)+1 := by
    linarith [(abs_lt.mp h₁).1,Nat.le_ceil ((n:ℝ)*h)]
  have hmt : m < (⌈n*h⌉₊:ℤ)+1 := by exact_mod_cast hmn
  exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hk,hn⟩,mem_range.mpr (by omega)⟩,by omega⟩

theorem avoid_resonance {S : Finset Nat.Primes} {u h δ : ℝ} (hu : 1 ≤ u)
    (hh : 1 ≤ h) (hd : δ ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hS : ∀ p ∈ S, exp u < (p.val:ℝ) ∧ (p.val:ℝ) ≤ exp u*2)
    (hs : 6*(n:ℝ)^2*h ≤ S.card)
    (hδ : 24*exp u*(n:ℝ)^2*δ*(u+1)^2 < S.card) :
    ∃ p ∈ S, ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ m : ℤ, δ ≤ |k*h/log p.val-m| := by
  by_contra! he
  choose! k hk hk' m hm using he
  let T := Icc (1:ℕ) n ×ˢ range (⌈n*h⌉₊+1)
  let f := fun p => (k p,(m p).toNat)
  have hm' (p) (hp : p ∈ S) :=
    index_mem hu hh hd (hk p hp) (hk' p hp) (log_range (hS p hp).1 (hS p hp).2).1 (hm p hp)
  have ht : T.Nonempty :=
    ⟨(1,0), mem_product.mpr ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,mem_range.mpr (by omega)⟩⟩
  have hh' : 0 < h := by linarith
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hcT : (T.card:ℝ) ≤ 3*(n:ℝ)^2*h := by
    unfold T
    rw [card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel]
    push_cast
    have hl : 1 ≤ n*h := one_le_mul_of_one_le_of_one_le hn' hh
    have ha : (⌈n*h⌉₊:ℝ)+1 ≤ 3*n*h := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ n*h by positivity)]
    exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨b,_,hb⟩ := shared_index f (fun p hp => (hm' p hp).1) ht
  let B := S.filter fun p => f p = b
  have hb' : (S.card:ℝ) ≤ 3*(n:ℝ)^2*h*B.card :=
    hb.trans (mul_le_mul_of_nonneg_right hcT (Nat.cast_nonneg _))
  have h2 : 2 ≤ B.card := by
    have h2' : 3*(n:ℝ)^2*h*2 ≤ 3*(n:ℝ)^2*h*B.card := by linarith
    exact_mod_cast le_of_mul_le_mul_left h2' (by positivity)
  obtain ⟨p,hp,q,hq,hpos,hsize⟩ := log_spread (S:=B)
    (fun a ha => hS a (mem_filter.mp ha).1) h2
  obtain ⟨hp,hpb⟩ := mem_filter.mp hp
  obtain ⟨hq,hqb⟩ := mem_filter.mp hq
  have hkq := congrArg Prod.fst (hqb.trans hpb.symm)
  have hmq := congrArg (fun x : ℕ × ℕ => (x.2:ℤ)) (hqb.trans hpb.symm)
  change k q = k p at hkq
  change ((m q).toNat:ℤ) = ((m p).toNat:ℤ) at hmq
  rw [(hm' q hq).2,(hm' p hp).2] at hmq
  have hq' := hm q hq
  rw [hkq,hmq] at hq'
  have hlen := colliding hu hh (hk p hp) (log_range (hS p hp).1 (hS p hp).2)
    (log_range (hS q hq).1 (hS q hq).2) hpos (hm p hp) hq'
  have hpb' := hb'.trans (mul_le_mul_of_nonneg_left hsize (by positivity))
  have hex := mul_le_mul_of_nonneg_left hlen
    (show 0 ≤ 12*exp u*(n:ℝ)^2 by positivity)
  linarith

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.avoid_resonance
