import GeomSweepSizes

/- The bound for the phase is chosen before the zoom, and works
   on the whole disk. The same induction controls the output vector. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite NumberField
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)

theorem sweep_bound (n : ℕ) (l : List ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : Trial G P g v n) (a : disk G P g m hk v n),
      let W := startVector G P g m x.2.1.val x.1 (n := n)
      let L := l.map (sheet G P g m hk v x.2.1.val x.1 a)
      size (Chain.result W x.2.2 L).W ≤ B ∧ |(Chain.remainder W x.2.2 L).re| ≤ B := by
  induction l with
  | nil =>
    obtain ⟨B,hB,h⟩ := start_bound G P g m v n
    exact ⟨B,hB,fun x _ => ⟨h x,by simpa [Chain.remainder] using hB⟩⟩
  | cons q l ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨C,_,hc⟩ := local_bound G P g m hk v n q
    let N := (liveNode G (D := D) m hk v n q).extend (liveRow (pin G D m) n q)
    obtain ⟨A,hA,ha⟩ := Step.height N (max B C) (hB.trans (le_max_left ..))
    refine ⟨B+A,add_nonneg hB hA,fun x a => ?_⟩
    let s := sheet G P g m hk v x.2.1.val x.1 a
    let W := startVector G P g m x.2.1.val x.1 (n := n)
    have hs := ha _ (s q) rfl (Chain.result W x.2.2 (l.map s)) x.2.2
      (le_max_of_le_left (h x a).1) (le_max_of_le_right (hc x a))
    simp only [List.map_cons,Chain.result,Chain.remainder,Complex.add_re]
    exact ⟨hs.1.trans (le_add_of_nonneg_left hB),
      (abs_add_le ..).trans (add_le_add (h x a).2 hs.2)⟩

variable [Nonempty X]
theorem uniform_scalar (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (b : ℕ) (τ : AlgebraicClosure E →+* ℂ),
      τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding →
      ∀ a : disk G P g m hk v n, |(scalar G P g m hk v τ b a).re| ≤ B := by
  obtain ⟨B,hB,h⟩ := sweep_bound G P g m hk v n (List.range (last (D ⊕ G.Col) n + 2))
  refine ⟨B+1,by positivity,?_⟩
  intro b τ hτ a
  let f := fun x => Chain.remainder (startVector G P g m τ b) x (tour G P g m hk v τ b a)
  have hf : |(𝔼 x, f x).re| ≤ B := by
    rw [← Joint.Noise.exp_re]
    exact (abs_expect_le ..).trans (expect_le univ_nonempty fun x _ =>
      (h ⟨b,⟨τ,hτ⟩,x⟩ a).2)
  change |((-1/2:ℂ) * (𝔼 x, f x)).re| ≤ B+1
  rw [Complex.mul_re]
  norm_num at hf ⊢
  linarith

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.uniform_scalar
