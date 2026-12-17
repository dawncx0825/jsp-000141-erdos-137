import ScalarFrameShadowGrowth

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X P S : Type} [Field K] [NumberField K]
  {n : ℕ} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {e h : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
  {d : ℕ} {T U : Finset P} {J : Sector}

variable [Fintype S] (b : Module.Basis S ℤ (𝓞 K))
  {Y : P → ℝ} {ℓ : ℝ}


section
omit [NumberField K]

def worst {V : Type} [Finite V] (f : V → ℝ) := sSup (insert 0 (Set.range f))

theorem worst_nonneg {V : Type} [Finite V] (f : V → ℝ) : 0 ≤ worst f :=
  le_csSup ((Set.finite_range _).insert 0).bddAbove (Set.mem_insert 0 _)

theorem le_worst {V : Type} [Finite V] (f : V → ℝ) (t : V) : f t ≤ worst f :=
  le_csSup ((Set.finite_range _).insert 0).bddAbove (.inr ⟨t,rfl⟩)

def initial (M : Fin n → Vec K n) := worst (fun i => coeffCost b (M i))

def increment (B : Bil K n) := expandCost (Fin B.m) + multCost b +
  worst (fun t : Fin n × Fin B.m => coeffCost b (B.fst t.1 t.2) + coeffCost b (B.snd t.1 t.2))

theorem increment_nonneg (B : Bil K n) : 0 ≤ increment b B :=
  add_nonneg (add_nonneg (expand_nonneg _) (mult_nonneg b)) (worst_nonneg _)

theorem within_product (B : Bil K n) {u w : ℝ} {y z : Vec K n}
    (hy : ∀ i, Within b u (y i)) (hz : ∀ i, Within b w (z i)) (i : Fin n) :
    Within b (u+w+increment b B) (B.prod y z i) := by
  let c := fun t : Fin n × Fin B.m => coeffCost b (B.fst t.1 t.2) + coeffCost b (B.snd t.1 t.2)
  rw [show u+w+increment b B = expandCost (Fin B.m)+(u+w+multCost b+worst c) by
    unfold increment c;ring]
  refine Within.addMany b fun j => ?_
  refine Within.mono b (Within.mul b (within_lin b (B.fst i j) hy) (within_lin b (B.snd i j) hz)) ?_
  have hh := le_worst c (i,j)
  change coeffCost b (B.fst i j) + coeffCost b (B.snd i j) ≤ worst c at hh
  linarith

def Circuit.width (Y : P → ℝ) (ℓ : ℝ) (C : Circuit K P n e weight I d T J) : ℝ := by
  induction C with
  | leaf l _ _ M => exact Y l + initial b M
  | gate _ _ _ _ _ B r s => exact r+s+increment b B+ℓ+ℓ+ℓ

theorem Circuit.width_nonneg (hY : ∀ l, 0 ≤ Y l) (hs : 0 ≤ ℓ)
    (C : Circuit K P n e weight I d T J) : 0 ≤ C.width b Y ℓ := by
  induction C with
  | leaf l _ _ M => exact add_nonneg (hY l) (worst_nonneg _)
  | gate _ _ _ _ _ B ih ik =>
    exact add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg ih ik) (increment_nonneg b B)) hs) hs) hs

end

end
end Erdos137.Scalar.Frame.Cold.Shadow
