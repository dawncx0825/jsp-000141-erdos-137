/-
Adapted from OpenAI math d8a83e95, NeutralSubstitution/Periods.lean, Apache 2.0.
A finite product of offset sets gives one common period for all conjugate
lattices. The period is enlarged so each Frobenius shift fixes each embedding.
-/
module
public import OAI.NumberTheory.Beal.NeutralSubstitution.Periods
import all OAI.NumberTheory.Beal.NeutralSubstitution.Periods

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Erdos364.Relative.Neutral

open Real Filter OAI.NumberTheory.Beal
open NeutralSubstitution
open scoped Classical Topology

def OrbitCover (e : ℕ) (p : Nat.Primes) {ι : Type} (D : ι → Band) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ (i : ι) (n : ℤ), (p.val : ℝ)^((e:ℤ)*n) * u ∈ D i

lemma OrbitCover.scale {e : ℕ} {p : Nat.Primes} {ι : Type} {D : ι → Band}
    (h : OrbitCover e p D) {c : ℝ} (hc : 0 < c) :
    OrbitCover e p (fun i => (D i).scale c hc) := by
  intro u hu
  obtain ⟨i, n, hn⟩ := h (u / c) (div_pos hu hc)
  exact ⟨i, n, by simpa [Band.mem_scale, mul_div_assoc] using hn⟩

variable {α : Type} [Fintype α]

private lemma dense (hpnt : PrimeEstimate.Result) (R : ℝ)
    (N : α → ℕ) (f : ∀ σ, Fin (N σ) → ℝ)
    (A : α → ℝ → Prop) (h : ∀ σ, ∀ᶠ t in atTop, ∃ i, A σ (t + f σ i))
    {ε : ℝ} (hε : 0 < ε) {e : ℕ} (he : 0 < e) :
    ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∀ (σ : α) (B y : ℝ), ∃ t ≥ B, A σ t ∧ Close ε (e * log p.val) t y := by
  have hpos : 0 < (e:ℝ) := by exact_mod_cast he
  let S := ∀ σ, Fin (N σ)
  let eq := Fintype.equivFin S
  obtain ⟨P, hP, T, -, hc⟩ := approx_crt hpnt R (Fintype.card S) (div_pos hε hpos)
  by_contra! hbad
  choose σ B y hy using (fun i => hbad _ (hP i))
  let j i := eq.symm i (σ i)
  have ht : ∀ᶠ t in atTop, ∀ i, B i ≤ t + f (σ i) (j i) := by
    rw [eventually_all]
    intro i
    filter_upwards [eventually_ge_atTop (B i - f (σ i) (j i))] with t ht
    exact sub_le_iff_le_add.mp ht
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((eventually_all.mpr h).and ht)
  obtain ⟨x, hx, hxy⟩ := hc (fun i => (y i - f (σ i) (j i) - t)/e)
  obtain ⟨ha,hb⟩ := ht (t + e*x) (le_add_of_nonneg_right (mul_nonneg hpos.le hx.1))
  choose a ha using ha
  let i := eq a
  apply hy i _ (hb i) (by simpa [j,i] using ha (σ i))
  obtain ⟨k, hk⟩ := hxy i
  refine ⟨k,?_⟩
  rw [le_div_iff₀ hpos, ← abs_of_pos hpos, ← abs_mul,abs_of_pos hpos] at hk
  convert hk using 2
  field_simp
  ring

theorem simultaneous [Nonempty α] (hpnt : PrimeEstimate.Result)
    (N : α → ℕ) (f : ∀ σ, Fin (N σ) → ℝ)
    {g : α → ℝ} (hg : ∀ σ, 0 < g σ)
    (A : α → ℝ → Prop) (h : ∀ σ, ∀ᶠ t in atTop, ∃ i, A σ (t + f σ i))
    {e : ℕ} (he : 0 < e) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m : ℝ) ≤ C * log p.val ∧
      ∀ B : ℝ, ∃ t : α → Fin m → ℝ,
        ∀ σ, (∀ i, B ≤ t σ i ∧ A σ (t σ i)) ∧
          OrbitCover e p (fun i => logBand (hg σ) (t σ i)) := by
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image g Finset.univ_nonempty
  let d := g a / 8
  have hd : 0 < d := div_pos (hg _) (by norm_num)
  refine ⟨e/d + 1, by positivity, fun R => ?_⟩
  obtain ⟨p, hp, hc⟩ := dense hpnt (max R 1) N f A h hd he
  let L := e * log p.val
  have hp1 : 1 ≤ log p.val := le_trans (le_max_right ..) hp
  have hL : 0 < L := mul_pos (by positivity) (zero_lt_one.trans_le hp1)
  let m := ⌊L / d⌋₊ + 1
  refine ⟨p, le_trans (le_max_left ..) hp, m, ?_, ?_⟩
  · rw [add_mul, div_mul_eq_mul_div, one_mul]
    simpa [m] using add_le_add (Nat.floor_le (div_pos hL hd).le) hp1
  intro B
  choose t ht ha' ht' using (fun σ (i : Fin m) => hc σ B ((i.val : ℝ) * d - g σ/2))
  refine ⟨t,fun σ => ⟨fun i => ⟨ht σ i,ha' σ i⟩,?_⟩⟩
  intro u hu
  obtain ⟨k,hk⟩ := (existsUnique_add_zsmul_mem_Ico hL (log u) 0).exists
  rw [zsmul_eq_mul,zero_add] at hk
  obtain ⟨n,hn,hn'⟩ := mesh hk.1 hd
  let i : Fin m := ⟨n,Nat.lt_succ_iff.mpr (Nat.le_floor (hn.trans
    (div_le_div_of_nonneg_right hk.2.le hd.le)))⟩
  obtain ⟨j,hj⟩ := ht' σ i
  refine ⟨i,k+j,?_⟩
  have hpos := mul_pos (zpow_pos (prime_pos p) ((e:ℤ)*(k+j))) hu
  rw [Band.mem_iff, logBand_lo, logBand_hi, ← exp_add, ← le_log_iff_exp_le hpos,
    ← log_lt_iff_lt_exp hpos, log_mul (zpow_pos (prime_pos p) _).ne' hu.ne',
    log_zpow, Int.cast_mul,Int.cast_natCast, Int.cast_add]
  rw [abs_le, show i.val = n from rfl] at hj
  rw [abs_le] at hn'
  dsimp [d,L] at hj hn'
  constructor <;> linarith [hg a,ha σ (Finset.mem_univ _)]

end Erdos364.Relative.Neutral
