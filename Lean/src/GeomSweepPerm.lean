import GeomSweepZero
import UpSeed

/- All extensions of an embedding give the same average phase.
   A single permutation of the seed labels works at every slot. -/
noncomputable section
namespace Erdos137.Relative.Multiplex.Gather
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open Cone Sensor WindowPrice WindowPrice.Mux Finset Clock Hermite NumberField
open scoped Classical BigOperators
attribute [local instance] seedFinite signalFinite noiseFinite
variable {E X D : Type} [Field E] [NumberField E] {A : Env X}
  (G : Joint.Plan E A) [Fintype D] [DecidableEq D] (P : Mux E A Unit D 1)
  (g : Factor) {n : ℕ} (m : Mark G) {κ : ℝ} (hk : 0 < κ)
  [Fintype X] (v : InfinitePlace E)
  (τ σ : AlgebraicClosure E →+* ℂ) (b : ℕ)
  (a : disk G P g m hk v n)

def changeSeeds (e : Equiv.Perm (Seed b)) (n : ℕ) :
    Equiv.Perm (((G.mux P).grid g n).Assign b) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) e)

section
variable (e : Equiv.Perm (Seed b))
  (he : ∀ x, σ (Seed.value (AlgebraicClosure E) (e x)) = τ (Seed.value (AlgebraicClosure E) x))
  (hσ : σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
  (hτ : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
  (x : ((G.mux P).grid g n).Assign b)

include he in
omit [Fintype X] in
theorem change_start :
    startVector G P g m σ b (changeSeeds G P g b e n x) = startVector G P g m τ b x := by
  funext p
  unfold startVector Device.lastValue
  exact congrArg (_ * ·) (he _)

include he hσ hτ in
theorem change_obs (q : ℕ) :
    obs G P g m v σ (changeSeeds G P g b e n x) (q := q) = obs G P g m v τ x := by
  unfold obs
  congr 1
  funext i
  have hc (z : E) : σ (algebraMap E (AlgebraicClosure E) z) = τ (algebraMap E (AlgebraicClosure E) z) :=
    RingHom.congr_fun (hσ.trans hτ.symm) z
  unfold Device.raw Device.base
  cases i.val.2 using Fin.cases with
  | zero => simp
  | succ j =>
    simp only [Fin.cases_succ,Device.letterAt,map_add,hc]
    exact congrArg (_ + ·) (he _)

include he hσ hτ in
theorem change_chain (l : List ℕ) :
    let W r := startVector G P g m r b (n := n)
    let L r := l.map (sheet G P g m hk v r b a)
    let y := changeSeeds G P g b e n x
    Chain.result (W σ) y (L σ) = Chain.result (W τ) x (L τ) ∧
    Chain.remainder (W σ) y (L σ) = Chain.remainder (W τ) x (L τ) := by
  induction l with
  | nil => exact ⟨congrArg State.start (change_start G P g m τ σ b e he x),rfl⟩
  | cons q l ih =>
    dsimp only at *
    simp only [List.map_cons,Chain.result,Chain.remainder]
    rw [ih.1,ih.2]
    simp only [Step.value,Step.correction,Step.incoming,sheet,
      change_obs G P g m v τ σ b e he hσ hτ x,and_self]

end

theorem scalar_swap (hτ : τ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding)
    (hσ : σ.comp (algebraMap E (AlgebraicClosure E)) = v.embedding) :
    scalar G P g m hk v σ b a = scalar G P g m hk v τ b a := by
  obtain ⟨e,he⟩ := Joint.Noise.seed_perm τ σ b
  unfold scalar Chain.compensation
  congr 1
  symm
  exact Fintype.expect_equiv (changeSeeds G P g b e n) _ _ fun x =>
    (change_chain G P g m hk v τ σ b a e he hσ hτ x _).2.symm

end Erdos137.Relative.Multiplex.Gather
#print axioms Erdos137.Relative.Multiplex.Gather.scalar_swap
