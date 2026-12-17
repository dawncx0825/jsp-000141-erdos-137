import GeomAsyncRows
import GeomCascadeScore

/- Each moving row has its own consecutive indices and its own
   potential. Only the interaction inequalities on terms with
   nonzero coefficients are required. -/
noncomputable section
namespace Erdos137.Relative.Cascade
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone ProbeCalculus Profile Filter Finset Sensor
open scoped Classical

variable {I : Type} {n : ℕ} {a u B : ℝ}

structure Phase (z : I → Column (n+1) a u B) (j : I → Fin n) where
  R : ℝ
  T : ℝ
  φ : I → ℝ
  nonneg : 0 ≤ B
  common : ∀ i k, (z i).r₀ = (z k).r₀
  size : ∀ i, R + |(z i).δ ((j i).val+1)| ≤ B * (z i).r₀
  low : ∀ i r, 0 < r → r < (z i).r₀ → (z i).G (j i).val r = a
  levels : ∀ i r, (z i).r₀ ≤ r → (z i).P ((j i).val+1) r = T + φ i/r
  extra : ∀ i r, (z i).r₀ ≤ r → (z i).P ((j i).val+1) r < (z i).G (j i).val r →
    r * (1+u) ≤ (z i).l ((j i).val+1) ∧
    ∀ k, (z i).G (j i).val r - (z k).G ((j k).val+1) r ≤ (z i).gap ((j i).val+1) + B

namespace Phase
variable {z : I → Column (n+1) a u B} {j : I → Fin n}

theorem score (o : Phase z j) (i k : I) {s : ℝ} (hs : 0 ≤ s)
    (hd : D (z k) ((j k).val+1) + (o.φ i - o.φ k) ≤ s)
    (ho : D (z i) ((j i).val+1) - o.R ≤ s)
    (r : ℝ) (hr : 0 < r) :
    (z i).G (j i).val r - s / r ≤
      max ((z k).F ((j k).val+1) r) ((z k).G ((j k).val+1) r) := by
  have hi := Nat.succ_lt_succ (j i).isLt
  have hk := Nat.succ_lt_succ (j k).isLt
  rcases lt_or_ge r (z i).r₀ with h|h
  · rw [o.low i r hr h]
    exact (sub_le_self _ (div_nonneg hs hr.le)).trans
      (((z k).available _ hk).le hr |>.trans (le_max_right ..))
  by_cases he : (z i).G (j i).val r ≤ (z i).P ((j i).val+1) r
  · refine (sub_le_sub he le_rfl).trans (le_max_of_le_left ?_)
    unfold Column.F
    apply le_max_of_le_right
    rw [o.levels i r h, o.levels k r (by rw [o.common k i]; exact h)]
    unfold D at hd
    field_simp
    linarith only [hd]
  obtain ⟨hl, he'⟩ := o.extra i r h (lt_of_not_ge he)
  have hg := mul_le_mul_of_nonneg_left hl ((z i).sep _ hi).le
  have hw := mul_le_mul_of_nonneg_right ((z i).wide _ hi) hr.le
  have hb := mul_le_mul_of_nonneg_left h o.nonneg
  have he'' : (z i).gap ((j i).val+1) + B ≤ s/r := by
    apply (le_div_iff₀ hr).mpr
    unfold D Column.d at ho
    linarith only [hg,hw,hb,ho,o.size i, neg_le_abs ((z i).δ ((j i).val+1))]
  exact le_max_of_le_right (by linarith only [he' k,he''])

end Phase

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
  {L : ScaledModel v κ} {X : L.ι → Type}
  [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
  {A : ∀ k, Env (X k)} [Fintype I] {start : I → ℕ}
  {R : Read L.series A} {cut : Cut} {q : ℕ}
  {z : I → Column (n+1) a u B} {x : I → ℕ → signal L X}

namespace Async
def of_phase
    (o : Phase (fun p : Moving start n q => z p.val.1) (fun p => p.val.2))
    (y : Moving start n q → signal L X) (ok : typed A cut y)
    (localInput : layer A cut a (fun p => (z p.val.1).G p.val.2.val) y ≤ R)
    {J : Moving start n q → Moving start n q → Type} [∀ i k, Fintype (J i k)]
    (m : ∀ i k, J i k → ∀ t, L.R t) (s : ∀ i k, J i k → ℝ)
    (val : ∀ i k t, L.Val (m i k t) (s i k t))
    (hd : ∀ i k t, D (z k.val.1) (k.val.2.val+1) + (o.φ i - o.φ k) ≤ s i k t)
    (ho : ∀ i k t, D (z i.val.1) (i.val.2.val+1) - o.R ≤ s i k t)
    (update : ∀ i, ∀ᶠ b in L.U, ∀ t, x i.val.1 i.val.2.val b t =
      y i b t + ∑ k, ∑ r, m i k r b * x k.val.1 (k.val.2.val+1) b t) :
    Step start R cut z x q where
  y := y
  ok := ok
  localInput := localInput
  J := J
  m := m
  s := s
  val := val
  score i k t := o.score i k (val i k t).nonneg (hd i k t) (ho i k t)
  update := update

end Async
end Erdos137.Relative.Cascade
#print axioms Erdos137.Relative.Cascade.Phase.score
#print axioms Erdos137.Relative.Cascade.Async.of_phase
