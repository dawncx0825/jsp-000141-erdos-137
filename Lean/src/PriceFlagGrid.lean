import PriceFlagPull
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Finset Matrix
open Scalar Erdos137.Scalar.Frame Erdos364.Relative Erdos137.Relative
open scoped Classical Matrix
noncomputable section
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} (I : Sector)
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq γ]
  {m : α → ℕ} {k n : ℕ} (f : Flag F)
  (Y : γ → Fin (n+1) ⊕ Whole m k → 𝓞 E)
  (δ : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ) (u₀ : Fin (n+1) → ℝ)

def hotRows : γ ⊕ Fin (n+1) ⊕ Whole m k → γ ⊕ Fin (n+1) ⊕ Whole m k → 𝓞 E :=
  Sum.elim (fun i => pureMatrix Y (.inl i)) (Sum.elim (flagGrid E γ m k n f)
    (fun i => pureMatrix Y (.inr (.inr i))))

def hotDepth : γ ⊕ Fin (n+1) ⊕ Whole m k → ℝ :=
  Sum.elim (fun i => δ (.inl i)) (Sum.elim u₀ (fun i => δ (.inr (.inr i))))

theorem flag_inverse (i : Fin (n+1)) : pureMatrix Y (.inr (.inl i)) =
    fun j => ∑ a, (flagMatrix E f n).adjugate i a * flagGrid E γ m k n f a j := by
  have hd : (flagMatrix E f n).det = 1 := by rw [flagMatrix,rho_det,flag_unimod,one_pow]
  rw [grid_identity]
  funext j
  rcases j with j|j|j
  · simp [flagGrid,rightPad]
  · change _ =
      ∑ a, (flagMatrix E f n).adjugate i a * flagMatrix E f n a j
    rw [← Matrix.mul_apply,adjugate_mul,hd,one_smul,Matrix.one_apply]
    by_cases h : i=j <;> simp [h,rightPad,Pi.single_apply,eq_comm]
  simp [flagGrid,rightPad]

theorem hot_reads {p : Nat.Primes} (b : Budget p)
    (hd : ∀ i, 0 ≤ δ (.inr (.inl i)) ∧ ∀ j, δ (.inr (.inl i)) ≤ u₀ j) :
    let A := tapRows (L:=L) I (p.val^b.n) univ (hotRows f Y) (hotDepth δ u₀)
    tapRows I (p.val^b.n) univ (flagGrid E γ m k n f) u₀ ≤ A ∧
      gridTap I (p.val^b.n) Y δ ≤ A := by
  intro A
  have hr (v : ℝ) (i) (h : v ≤ hotDepth δ u₀ i) :
      readsAt I A v (modForm (p.val^b.n) (hotRows f Y i)) :=
    reads_row I _ _ _ _ (mem_univ i) h
  constructor
  · exact Finset.sup_le (fun i _ => hr _ (.inr (.inl i)) le_rfl)
  refine Finset.sup_le fun i _ => ?_
  change readsAt I A (δ i) (modForm _ (pureMatrix Y i))
  rcases i with i|i|i
  · exact hr _ (.inl i) le_rfl
  · rw [flag_inverse f Y i,← mix_mod (b:=b)]
    refine reads_sum I A (hd i).1 _ _ ?_
    exact fun j _ => hr _ (.inr (.inl j)) ((hd i).2 j)
  exact hr _ (.inr (.inr i)) le_rfl

end
end Erdos137.Price
#print axioms Erdos137.Price.hot_reads
