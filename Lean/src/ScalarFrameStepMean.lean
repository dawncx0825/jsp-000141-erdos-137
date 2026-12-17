import ScalarFramePricedSquare

namespace Erdos137.Scalar.Frame.Polar
open Finset NumberField Matrix Erdos137.Price Erdos137.Up Erdos137.Relative
open scoped Classical BigOperators
noncomputable section
variable {K J : Type} [Field K] [NumberField K] [DecidableEq J] [Fintype J]
  {n r d : ℕ}

variable (v : InfinitePlace K) (b : J → ℝ)
    (R : J → Coordinates n J → K) (z : J → ℕ)
    (A : Coordinates n J → Coordinates n J → 𝓞 K)
    (hi : ∀ i j, IsIntegral ℤ ((z i:K)*R i j)) (o : Option J → ℕ)

local notation "C" => Coordinates n J

theorem step_priced (ho : Function.Injective o) (a : Option J)
    (B : Matrix (Fin r) C ℂ) (W : Matrix (Fin d) C ℂ)
    (hb : Covers B (fun j => o (part j) < o a))
    (hw : Covers W (fun j => part j = a)) :
    stepLog (graphRows R z A hi) o (baseSizes K C b) a v.embedding =
      logNorm (pricedTest (widths C b) (weightedRows v b R z A hi) (Up.stack B W)) -
      logNorm (pricedTest (widths C b) (weightedRows v b R z A hi) B) := by
  have hcov : Covers (Up.stack B W) (fun j => o (part j) < o a + 1) := by
    refine hb.stack hw ?_ ?_
    · intro j hl he
      rw [he] at hl
      exact hl.false
    intro j
    rw [Nat.lt_succ_iff,le_iff_lt_or_eq,ho.eq_iff]
  exact congrArg₂ (· - ·) (prefix_priced v b R z A hi o _ hcov)
    (prefix_priced v b R z A hi o _ hb)

theorem swept_bundle {T : Type} [Fintype T] (p : T → InfinitePlace K)
    (c : T → ℝ) (l : T → ℕ) (U : ∀ i, Matrix (Fin (l i)) C ℂ) :
    sweptLengths b R z A hi (bundle p c l U) = ∑ i, c i *
      (logNorm (pricedTest (widths C b) (weightedRows (p i) b R z A hi) (U i)) -
       logNorm (widths C b * diffRows (weightedRows (p i) b R z A hi))) :=
  Equiv.sum_comp (Fintype.equivFin T).symm (fun i => c i *
      (logNorm (pricedTest (widths C b) (weightedRows (p i) b R z A hi) (U i)) -
       logNorm (widths C b * diffRows (weightedRows (p i) b R z A hi))))

theorem step_mean (ho : Function.Injective o) (a : Option J)
    (B : Matrix (Fin r) C ℂ) (W : Matrix (Fin d) C ℂ)
    (hb : Covers B (fun j => o (part j) < o a))
    (hw : Covers W (fun j => part j = a)) :
    sweptLengths b R z A hi (quotientTerms B (meanPrefix K W)) =
    (Fintype.card (InfinitePlace K):ℝ)⁻¹ *
      ∑ v : InfinitePlace K, stepLog (graphRows R z A hi) o (baseSizes K C b) a v.embedding := by
  rw [quotientTerms,swept_bundle,Fintype.sum_prod_type,mul_sum]
  refine Fintype.sum_equiv (Fintype.equivFin (InfinitePlace K)).symm _ _ fun i => ?_
  rw [Fintype.sum_bool,step_priced _ b R z A hi o ho a B W hb hw]
  simp only [meanPrefix,ite_true,Bool.false_eq_true,ite_false]
  ring!

variable {u : K} (hu : u^2=3) (l : ℕ) (j : FinitePlace K → Fin 12)

theorem step_scheduled (ho : Function.Injective o) (a : Option J) :
    blockLength (measuredScale n b R z A hi (scheduled hu l j n o)) a =
    (Fintype.card (InfinitePlace K):ℝ)⁻¹ *
      ∑ v : InfinitePlace K, stepLog (graphRows R z A hi) o (baseSizes K C b) a v.embedding := by
  cases a with
  | none =>
    have hb : Covers (Up.pick (prevMap o none) (Fin (n+1))) (fun j => o (part j) < o none) := by
      have he : (fun j : C => o (part j) < o none) =
          Sum.elim (fun _ => False) (fun z => o (some z) < o none) := by
        funext x; cases x <;> simp [part]
      rw [he]
      exact covers_prev o none
    exact step_mean b R z A hi o ho none _ _ hb covers_main
  | some a =>
    exact step_mean b R z A hi o ho (some a) _ _ (covers_earlier o a) (covers_scalar a)

end
end Erdos137.Scalar.Frame.Polar
