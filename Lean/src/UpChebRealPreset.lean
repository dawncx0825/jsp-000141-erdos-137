import UpChebRealPools

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real
open scoped Classical Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K]

def priceBase (D n : ℕ) := (n:ℝ)*(D*n)*(n+1) + n + 1

def Preset (K : Type) [Field K] [NumberField K] (C : ℝ) (D n : ℕ)
    (p₀ : Nat.Primes) (U : ℝ) : Prop :=
  ∃ l : List Nat.Primes, l.length = 1 + n*(D*n) ∧
    (∀ p ∈ l, p ≠ p₀ ∧ Eligible K C p ∧ (n:ℝ) < log p.val ∧ log p.val < U) ∧
    0 ≤ U-charge l ∧ U-charge l < 1 / 2^n

theorem preset_at {C : ℝ} {D n : ℕ}
    (hs : ∀ u : ℝ, (n:ℝ) ≤ u → ∀ p₀ : Nat.Primes, ∃ S : Finset Nat.Primes,
      Pool K C u p₀ S ∧ 2*2^n ≤ S.card ∧ 8*exp u ≤ (D:ℝ)*u*S.card)
    (p₀ : Nat.Primes) (U : ℝ) (hU : priceBase D n ≤ U) :
    Preset K C D n p₀ U := by
  obtain ⟨S,hS,hnS,hmS⟩ := hs n le_rfl p₀
  have hS' (p) (hp : p ∈ S) := And.intro (hS p hp).1 (hS p hp).2.1
  obtain ⟨b,hb,hb',hh⟩ := dyadic_price (Nat.cast_nonneg n) hS' n (D*n)
    hnS (by push_cast; exact hmS)
  push_cast at hb'
  let u := U-b-1
  unfold priceBase at hU
  have hu : (n:ℝ) ≤ u := by unfold u; linarith
  obtain ⟨T,hT,hnT,_⟩ := hs u hu p₀
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) hnT)
  obtain ⟨hpl,hpr,hp₀,hpE⟩ := hT p hp
  obtain ⟨hl,hr⟩ := log_range hpl hpr
  have hy : 0 ≤ U-b-log p.val := by unfold u at hr; linarith
  have hy' : U-b-log p.val < 1 := by unfold u at hl; linarith
  obtain ⟨l,hsize,hall,hlo,hhi⟩ := hh _ hy hy'
  have hc : charge (p::l) = log p.val + charge l := by simp [charge]
  refine ⟨p::l,by rw [List.length_cons,hsize,add_comm],?_,?_,?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · refine ⟨hp₀,hpE,hu.trans_lt hl,?_⟩
      unfold u at hr
      linarith
    obtain ⟨hql,hqr,hq₀,hqE⟩ := hS q (hall q hq)
    obtain ⟨hlo',hhi'⟩ := log_range hql hqr
    exact ⟨hq₀,hqE,hlo',hhi'.trans_le (by unfold u at hu; linarith)⟩
  · rw [hc]; linarith
  · rw [hc]; linarith

theorem presets (K : Type) [Field K] [NumberField K] :
    ∃ (C : ℝ) (D : ℕ), 0 < C ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (p₀ : Nat.Primes) (U : ℝ), priceBase D n ≤ U → Preset K C D n p₀ U := by
  obtain ⟨C,D,hC,hD,h⟩ := many_windows K
  refine ⟨C,D,hC,hD,?_⟩
  exact h.mono fun _ hs => preset_at hs

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.presets
