import UpChebRealSteer
import UpChebRealCalendar

namespace Erdos137.PrimeSplit
open NumberField Filter Finset Real Erdos137.Up.Calendar
open scoped Classical Topology
noncomputable section

def timing (G : ℕ) := exp ((log G)^2)

theorem timing_limit : Tendsto timing atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp go)

theorem timing_small (k : ℕ) :
    ∀ᶠ G : ℕ in atTop, ∀ u : ℝ, (log G)^4 ≤ u → (timing G)^k ≤ exp u := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp go
  filter_upwards [h.eventually (eventually_ge_atTop (k:ℝ))] with G hG u hu
  change (k:ℝ) ≤ (log G)^2 at hG
  rw [timing,← exp_nat_mul,exp_le_exp]
  exact le_trans (by linarith [mul_le_mul_of_nonneg_right hG (sq_nonneg (log G))] :
    (k:ℝ)*(log G)^2 ≤ (log G)^4) hu

def Stock (K : Type) [Field K] [NumberField K] (C D : ℝ) (G : ℕ) :=
  ∀ u : ℝ, (log G)^4 ≤ u → ∀ p₀ : Nat.Primes, ∃ S : Finset Nat.Primes,
    Pool K C u p₀ S ∧ 8*exp u ≤ D*u*S.card

theorem stock_limit (K : Type) [Field K] [NumberField K] :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ G : ℕ in atTop, Stock K C D G := by
  obtain ⟨C,D,hC,hD,hs⟩ := many_windows K
  obtain ⟨n,hn⟩ := hs.exists
  refine ⟨C,D,hC,by exact_mod_cast hD,?_⟩
  have ht := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp go
  filter_upwards [ht.eventually (eventually_ge_atTop (n:ℝ))] with G hG u hu p₀
  obtain ⟨S,hS,_,hz⟩ := hn u (le_trans hG hu) p₀
  exact ⟨S,hS,hz⟩

variable {K I : Type} [Field K] [NumberField K] {C D : ℝ}

def Assign (K : Type) [Field K] [NumberField K] (C : ℝ) (G a b : ℕ)
    (S : Finset I) (p₀ : Nat.Primes) (u : I → ℝ) :=
  ∃ p : I → Nat.Primes, (∀ i ∈ S, p i ≠ p₀ ∧ Eligible K C (p i) ∧
    u i < log (p i).val ∧ log (p i).val < u i + 1) ∧
    CanPlace S p (1 / timing G ^ a) (timing G ^ b)

theorem assign_limit (hd : 0 < D) (hs : ∀ᶠ G : ℕ in atTop, Stock K C D G)
    (S : Finset I) (a : ℕ) :
    ∃ b : ℕ, ∀ᶠ G : ℕ in atTop, ∀ (p₀ : Nat.Primes) (u : I → ℝ),
      (∀ i, (log G)^4 ≤ u i) → (∀ i, u i + 1 ≤ timing G) →
      Assign K C G a b S p₀ u := by
  induction S using Finset.induction_on generalizing a with
  | empty =>
    refine ⟨0,Eventually.of_forall fun G p₀ u _ _ => ⟨fun _ => p₀,
      by simp,fun x => ⟨0,le_rfl,by simp,by simp⟩⟩⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb⟩ := ih (13+a*4)
    refine ⟨13+a*3+b,?_⟩
    filter_upwards [hb,hs,timing_limit.eventually (eventually_ge_atTop 4),
      timing_limit.eventually (eventually_ge_atTop D),timing_small (8+a*2+b),
      go.eventually (eventually_ge_atTop 1)] with G hB hS hT hD hbig hg p₀ u hl hu
    obtain ⟨p,hp,h⟩ := hB p₀ u hl hu
    obtain ⟨P,hP,hm⟩ := hS _ (hl i) p₀
    have he := hbig _ (hl i)
    rw [pow_add,pow_add,pow_mul] at he
    rw [pow_add,pow_mul] at h
    have ht : 1 ≤ timing G := by linarith
    obtain ⟨q,hq,ha⟩ := steer hi hT (one_le_pow₀ (n:=a) ht) (one_le_pow₀ (n:=b) ht)
      h ((one_le_pow₀ hg).trans (hl i)) (hu i) hd hD he hP hm
    refine ⟨Function.update p i q,?_,by rwa [pow_add,pow_add,pow_mul]⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]
      obtain ⟨hlo,hhi,hne,hE⟩ := hP q hq
      exact ⟨hne,hE,log_range hlo hhi⟩
    · have hji : j ≠ i := by rintro rfl; contradiction
      rw [Function.update_of_ne hji]
      exact hp j hj

theorem simultaneous (K I : Type) [Field K] [NumberField K] [Fintype I] (a : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 0 < C ∧ ∀ᶠ G : ℕ in atTop, ∀ (p₀ : Nat.Primes) (u : I → ℝ),
      (∀ i, (log G)^4 ≤ u i) → (∀ i, u i + 1 ≤ timing G) →
      ∃ p : I → Nat.Primes, (∀ i, p i ≠ p₀ ∧ Eligible K C (p i) ∧
        u i < log (p i).val ∧ log (p i).val < u i + 1) ∧
      CanPlace univ p ((eps G)^a) (exp ((b:ℝ)*(log G)^2)) := by
  obtain ⟨C,D,hC,hD,hs⟩ := stock_limit K
  obtain ⟨b,hb⟩ := assign_limit hD hs (univ : Finset I) a
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hb] with G hg p₀ u hl hu
  obtain ⟨p,hp,h⟩ := hg p₀ u hl hu
  refine ⟨p,fun i => hp i (mem_univ i),?_⟩
  rw [eps,exp_neg,inv_pow,exp_nat_mul]
  simpa only [timing,one_div] using h

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.simultaneous
