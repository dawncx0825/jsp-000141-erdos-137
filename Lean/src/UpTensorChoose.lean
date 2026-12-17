import UpTensorGrowth
import UpTensorSelect

namespace Erdos137.Calibration
open Real Finset
open scoped Classical BigOperators
noncomputable section
variable {I A L : Type} [Fintype I] [Fintype A] [Nonempty A] [Fintype L] [Nonempty L]

/-- The two clipped sweeps needed for a single full alphabet. -/
structure Bounds (D : ℝ) (h : I → A → ℝ) (p : (I → A) → ℝ)
    (f : ((I → A) → ℝ) → ℝ) (H n M R ε δ : ℝ) : Prop where
  steps : ∀ i j, h i j ∈ Set.Icc 0 H
  fees : ∀ j, |p j| ≤ M
  mono : Monotone f
  lower : let l := D + mean h - 2*H*n^3
          sweep p f R ε (fun _ => l) (fun j => max (depth D h j) l) ∧
          discrepancy p f (fun _ => l) ≤ δ
  upper : let u := D + mean h + 2*H*n^3
          sweep p f R ε (fun j => min (depth D h j) u) (fun _ => u) ∧
          -δ ≤ discrepancy p f (fun _ => u)

variable {D H n M R ε δ : ℝ}

theorem Bounds.apply {h : I → A → ℝ} {p : (I → A) → ℝ}
    {f : ((I → A) → ℝ) → ℝ} (B : Bounds D h p f H n M R ε δ)
    (hH : 0 < H) (hn : 1 ≤ n) (hs : (Fintype.card I:ℝ) ≤ n^4)
    (hM : Fintype.card I*H ≤ M) (hB : 2*H*n^3 ≤ M) (hr : 0 ≤ R) :
    |discrepancy p f (depth D h)| ≤ remainder H n M R ε δ :=
  variation D h p f B.steps hH hn hs hM hB hr B.fees B.mono
    B.lower.1 B.upper.1 B.lower.2 B.upper.2

variable {S : Type*} (valid : ℕ → S → Prop) (child : ℕ → S → S → S → Prop)
    (step : S → I → A → ℝ) (p : S → L → (I → A) → ℝ)
    (f : S → L → ((I → A) → ℝ) → ℝ)

def score (D : ℝ) (x : S) :=
  𝔼 l, discrepancy (p x l) (f x l) (depth D (step x))

theorem choose_level {G : ℕ} {ρ η : ℝ}
    (hH : 0 < H) (hn : 1 ≤ n) (hs : (Fintype.card I:ℝ) ≤ n^4)
    (hM : Fintype.card I*H ≤ M) (hB : 2*H*n^3 ≤ M) (hr : 0 ≤ R)
    (h₀ : ∃ x, valid 0 x)
    (ht : ∀ i ≤ G, ∀ x, valid i x → ∀ l, Bounds D (step x) (p x l) (f x l) H n M R ε δ)
    (ha : ∀ i < G, ∀ x, valid i x → ∀ y z, child i x y z →
       valid (i+1) z ∧ step y = step x ∧ p y = p x ∧
       ∀ l, f x l (depth D (step x)) - ρ ≤ f y l (depth D (step x)))
    (hgap : 2 * remainder H n M R ε δ < G*η) :
    ∃ i < G, ∃ x, valid i x ∧ ∀ y z, child i x y z →
      score step p f D z ≤ score step p f D y + η + ρ := by
  let B := remainder H n M R ε δ
  have hb (i) (hi : i ≤ G) (x) (hx : valid i x) (l) :=
    abs_le.mp ((ht i hi x hx l).apply hH hn hs hM hB hr)
  refine select valid (score step p f D) child (a := -B) (b := B) ?_ ?_ ?_ ?_
  · obtain ⟨x,hx⟩ := h₀
    exact ⟨x,hx,le_expect univ_nonempty fun l _ => (hb 0 (Nat.zero_le _) x hx l).1⟩
  · exact fun x hx => expect_le univ_nonempty fun l _ => (hb G le_rfl x hx l).2
  · intro i hi x hx y z hc
    obtain ⟨hv,he,hp,hf⟩ := ha i hi x hx y z hc
    refine ⟨hv,?_⟩
    unfold score discrepancy
    rw [he,hp,← expect_const (univ_nonempty (α:=L)) ρ,← expect_sub_distrib]
    exact expect_le_expect fun l _ => by linarith [hf l]
  · unfold B
    linarith

end
end Erdos137.Calibration
#print axioms Erdos137.Calibration.choose_level
