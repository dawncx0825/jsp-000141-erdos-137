import UpMetric

namespace Erdos137.Up
open Erdos137.Relative Erdos137.Shift Erdos137.Shift.Band Erdos137.Scalar Erdos137.Scalar.Sink
open Finset NumberField Filter Module Real
open scoped Classical Topology
noncomputable section

def Slow (Λ : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 1 ≤ Λ n) ∧ Tendsto (fun n : ℕ => log (Λ n)/(n:ℝ)) atTop (𝓝 0)

lemma pay_slow {Λ : ℕ → ℝ} (hl : Slow Λ) (c ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, log (Λ n)*c*((n:ℝ)+1)*n ≤ ε*index n := by
  have ht : Tendsto (fun n : ℕ => log (Λ n)/(n:ℝ)*(6*c)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hl.2.mul_const (6*c)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds he)] with n hn hv
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0 < (n:ℝ))] at hv
  have hh : log (Λ n)*(6*c) ≤ ε*((n:ℝ)+2) := by linarith
  have h := mul_le_mul_of_nonneg_right hh (show 0 ≤ ((n:ℝ)+1)*n by positivity)
  unfold index
  linarith only [h]

variable {I G K : Type} [Field K] [Fintype I] {X M : ℕ}
  {E : Type} [Field E] [NumberField E] [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) (hm : M.Prime) (hf : (X:ℝ) < M-1)
  (C : Family G K I X) (h : I → (ZMod M)ˣ)
  (act : ∀ i, C.J i → Gal(E/ℚ))

theorem metric_slow [IsGalois ℚ E] (hi : ∀ i, Function.Injective (act i))
    (ho : ∀ i j, (orbit hm hf (h i)).side ((C.slice i).side j) = hζ.autToPow ℚ (act i j))
    (r k : ℕ) (Λ : ℕ → ℝ) (ε : ℝ) (hl : Slow Λ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (Z w : ℕ), (Z:ℝ) ≤ 32*n →
    ∀ (Y : ℝ) (Q : ∀ i, Lines (C.J i) (orbit hm hf (h i)) Y Z), ∀ t : ℝ, 1 ≤ t →
      log (Λ n) * packetMass hζ hm hf C h act Q r n w k t ≤ (finrank ℚ E:ℝ)*(ε*index n) := by
  filter_upwards [pay_slow hl (slope C r k) ε he,hl.1] with n hn hn'
  intro Z w hz Y Q t ht
  have hp := packetMass_le hζ hm hf C h act Q hi ho r n w k hz ht
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank] at hp
  refine (mul_le_mul_of_nonneg_left hp (log_nonneg hn')).trans ?_
  exact (le_of_eq (by ring : log (Λ n) * ((finrank ℚ E:ℝ) * (slope C r k*(n+1)*n)) =
    (finrank ℚ E:ℝ) * (log (Λ n)*slope C r k*(n+1)*n))).trans
    (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))

end
end Erdos137.Up
#print axioms Erdos137.Up.metric_slow
