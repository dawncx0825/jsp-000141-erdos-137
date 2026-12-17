import GeomEdgeOutput

/- At H the ratio V₀ᵢ / V₀ₖ occurs only for well separated scores.
   The resulting integral endomorphism is common to all assignments. -/
noncomputable section
namespace Erdos137.Relative.Hermite.Outlet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.PowerPrice
open Gauss Cone Finset Newton MvPolynomial
open scoped Classical

variable {A X I K : Type} [Field A] [Field K] [NumberField K]
  [Fintype I] [Finite X] [Nonempty X] {ι : I → Type} [∀ i, Fintype (ι i)]
  {R : Wired A X ι} {j : K →+* A}
  (O : Outlet R) {w : Var X ι → ℝ} {M : ℝ} (S : Gauss.System j)

omit [Finite X] [Nonempty X] in
theorem input_av (hw : ∀ i, 0 ≤ w (O.coord i))
    (hz : ∀ x i, High (shiftWeight w M) 0 (O.z x i)) (i : I) (x : X) :
    S.cold.av (O.input S (shiftWeight w M) i x) ≤ 1 := by
  apply (PriceAt.mem_int ..).mp
  exact ((High.var (some (O.coord i))).mul (hz x i)).cold S
    (add_nonneg (hw i) le_rfl)

set_option maxHeartbeats 650000 in
omit [Finite X] [Nonempty X] in
theorem integral (h : O.Scores w M) :
    O.model.IntegralAt S (shiftWeight w M) (O.input S (shiftWeight w M)) := by
  let v := shiftWeight w M
  let f := S.arena.eval v
  have hh {P : MvPolynomial (Var X ι) A} (hp : High w M P) :
      f (warp P) ∈ S.cold.int :=
    (hp.warp h.nonneg).cold S (sub_nonneg.mpr le_rfl)
  refine ⟨?_,fun i k => hh (h.cov i k),?_⟩
  · change f (1 + warp O.scalar) ∈ _
    rw [map_add,map_one]
    exact add_mem (one_mem _) (hh h.scalar)
  let r (i : I) : S.cold.int := ⟨f (warp (O.r i)), hh (h.offset i)⟩
  let c (i k : I) : S.cold.int :=
    ⟨f (O.cross i k) / S.arena.x v (some (O.coord k)),
      (O.cross_high h i k).ratio S _ le_rfl⟩
  refine ⟨fun i => MvPolynomial.X i + ∑ k, C (c i k) * MvPolynomial.X k + C (r i), ?_⟩
  intro x i
  change f (O.V i * O.z x i + ∑ k, O.cross i k * O.z x k + warp (O.r i)) = _
  simp only [map_add, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, input, V, f, Arena.eval_X]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl
  refine sum_congr rfl fun k _ => ?_
  have hn : S.arena.x v (some (O.coord k)) ≠ 0 := by
    intro he
    have hh' := S.generic_cold.av_x v (some (O.coord k))
    rw [he,map_zero] at hh'
    exact (Real.exp_pos _).ne hh'
  change f (O.cross i k) * f (O.z x k) =
    (f (O.cross i k) / S.arena.x v (some (O.coord k))) *
      (S.arena.x v (some (O.coord k)) * f (O.z x k))
  rw [← mul_assoc,div_mul_cancel₀ _ hn]

end Erdos137.Relative.Hermite.Outlet
#print axioms Erdos137.Relative.Hermite.Outlet.input_av
#print axioms Erdos137.Relative.Hermite.Outlet.integral
