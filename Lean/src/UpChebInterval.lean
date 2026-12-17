import UpChebMean
import UpFrobAlign
namespace Erdos137.PrimeSplit
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT Filter Real Finset NumberField
open scoped Topology Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]

def block (b c s : ℝ) := primes ⌊s*c⌋₊ \ primes ⌊s*b⌋₊

theorem mem_block {b c s : ℝ} (p : Nat.Primes) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    p ∈ block b c s ↔ s*b < p.val ∧ (p.val:ℝ) ≤ s*c := by
  refine Iff.trans Finset.mem_sdiff ?_
  rw [mem_primes,mem_primes,Nat.le_floor_iff (mul_nonneg hs hc),
    Nat.le_floor_iff (mul_nonneg hs hb),not_le,and_comm]

theorem block_limit {m : Nat.Primes → ℝ} {a b c : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (h : Tendsto (fun x : ℝ => mass m x / x) atTop (𝓝 a)) :
    Tendsto (fun s : ℝ => (∑ p ∈ block b c s, m p * log p.val) / s)
      atTop (𝓝 (a*(c-b))) := by
  rw [mul_sub]
  apply ((mass_scale (hb.trans_le hbc) h).sub (mass_scale hb h)).congr'
  filter_upwards [eventually_ge_atTop 0] with s hs
  have he : primes ⌊s*b⌋₊ ⊆ primes ⌊s*c⌋₊ := by
    intro p hp
    exact mem_primes.mpr ((mem_primes.mp hp).trans
      (Nat.floor_mono (mul_le_mul_of_nonneg_left hbc hs)))
  rw [block,sum_sdiff_eq_sub he,sub_div]
  rfl

def Distribution (E : Type) [Field E] [NumberField E] : Prop :=
  ∀ a : Gal(E/ℚ), Tendsto (fun s : ℝ => mass (share a) s / s)
    atTop (𝓝 (1 / (Fintype.card Gal(E/ℚ) : ℝ)))

theorem share_bound (a : Gal(E/ℚ)) (p : Nat.Primes) : 0 ≤ share a p ∧ share a p ≤ 1 := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  let ι := Classical.ofNonempty (α := E →+* PadicAlgCl p.val)
  unfold share
  rw [← average_hom p ι (fun v => if OAI.NumberTheory.Beal.frob v = a then (1:ℝ) else 0)]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => ?_) ?_
  · split <;> norm_num
  · simp

end
end Erdos137.PrimeSplit
#print axioms Erdos137.PrimeSplit.block_limit
#print axioms Erdos137.PrimeSplit.share_bound
