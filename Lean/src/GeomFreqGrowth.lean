import GeomGridPhase
import GeomLayerTri

/- The normalized frequency of each moving weight is the
   endpoint of its actual sheet. A bounded difference from T
   times this endpoint suffices, uniformly over the allowable
   changes of the radii. -/
noncomputable section
namespace Erdos137.Relative.Multiplex
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Hermite Cascade Filter
open scoped Classical BigOperators
namespace Prelude
variable {K X J D : Type} [Field K] {A : Env X} {N : ℕ}
  {P : Mux K A J D N} {i : D} {γ : Fin (N+1) → ℝ} {T u B r₀ : ℝ}

def drift (P : Mux K A J D N) (i : D) :=
  2*(rate (P.base i) 0 + P.start i * (P.base i).lo)

theorem difference (a : Fit P i γ T u B r₀) (h : 2*P.start i ≤ T) (j : ℕ) :
    |T * freq P T i (j+1) - T * (bandAt (P.base i) j).lo| ≤ drift P i := by
  have hs := start_pos P i
  have hp := mul_pos hs (P.base i).pos
  have hc := add_pos (rate_pos (P.base i) 0) hp
  unfold drift
  cases j with
  | succ j => rw [freq,sub_self,abs_zero]; positivity
  | zero =>
    rw [freq,bandAt_zero,root_formula P T i a.late,mul_add,add_sub_cancel_left]
    have ht : 0 < T := by linarith only [hs,h]
    have hb : 0 < T-P.start i := by linarith only [hs,h]
    rw [abs_of_pos (mul_pos ht (div_pos hc hb)),← mul_div_assoc]
    apply (div_le_iff₀ hb).mpr
    linarith only [mul_le_mul_of_nonneg_right h hc.le]

theorem measured (a : Fit P i γ T u B r₀) (h : 2*P.start i ≤ T) (j : Fin (N+1)) :
    |Cascade.D a.strip.column (j.val+1) - T*(bandAt (P.base i) j.val).lo| ≤
      drift P i + B*r₀ := by
  change |gap P T i γ (j.val+1) * freq P T i (j.val+1) + a.δ (j.val+1)
    - T*(bandAt (P.base i) j.val).lo| ≤ _
  rw [gap,step_succ,add_mul,div_mul_cancel₀ _ (a.positive.trans_le (a.lower _)).ne']
  have hj := Nat.succ_lt_succ j.isLt
  obtain ⟨h₁,h₂⟩ := abs_le.mp (difference a h j.val)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (a.amount _ hj)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (a.diff _ hj)
  have hp := mul_pos a.budget a.positive
  exact abs_le.mpr ⟨by linarith only [h₁,h₃,h₅,hp],by linarith only [h₂,h₄,h₆,hp]⟩

end Prelude

namespace Clock
open Prelude
variable {I α : Type} [Fintype I]

theorem separate (v C : I → ℝ) (hv : ∀ i, 0 < v i) (M : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ w : I → ℝ, (∀ i, |w i - T*v i| ≤ C i) →
      (∀ i, M ≤ w i) ∧ (∀ i j, v i < v j → w i + M ≤ w j) := by
  have h₁ : ∀ᶠ T : ℝ in atTop, ∀ i, (C i + M)/v i ≤ T :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have h₂ : ∀ᶠ T : ℝ in atTop, ∀ i j, (C i+C j+M)/(v j-v i) ≤ T :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [h₁,h₂] with T ha hb
  intro w hw
  constructor
  · intro i
    linarith only [(div_le_iff₀ (hv i)).mp (ha i),(abs_le.mp (hw i)).1]
  · intro i j h
    linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp (hb i j),
      (abs_le.mp (hw i)).2,(abs_le.mp (hw j)).1]

variable {D E X : Type} [Field E] [Fintype D] [DecidableEq D]
    {A : Env X} (c : I ↪ D) (P : Mux E A Unit D 1) (g : Factor)
    (n q : ℕ) (u B r₀ M : ℝ)

theorem late_weights (hm : 0 ≤ M) :
    ∀ᶠ T : ℝ in atTop, ∀ (γ : Selected c n → Fin (n+1+1) → ℝ)
      (fit : ∀ p, Fit (P.grid g n) p.val (γ p) T u B r₀)
      (w : α → ℝ) (coord : Live c n q → α), (∀ a, 0 ≤ w a) →
      (∀ i, w (coord i) = Cascade.D (fit i.val.1).strip.column (i.val.2.val+1)) →
      Layer.Order.Weights (ν c P g) w coord M := by
  let C (i : Live c n q) := drift (P.grid g n) i.val.1.val + B*r₀
  have he := separate (ν c P g) C (fun i => (bandAt _ _).pos) (Node.allowance (Live c n q) M)
  have hs : ∀ᶠ T : ℝ in atTop, ∀ p : Selected c n, 2*(P.grid g n).start p.val ≤ T :=
    eventually_all.mpr fun p => eventually_ge_atTop _
  filter_upwards [he,hs] with T h ht
  intro γ fit w coord hw hd
  obtain ⟨hl,hi⟩ := h (fun i => w (coord i)) (fun i => by
    rw [hd]
    exact measured (fit i.val.1) (ht _) i.val.2)
  exact ⟨hw,hm,hl,hi⟩

end Clock
end Erdos137.Relative.Multiplex
#print axioms Erdos137.Relative.Multiplex.Clock.late_weights
