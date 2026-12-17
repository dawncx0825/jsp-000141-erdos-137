import ScalarFrameShadowLoaded

namespace Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice SectorTap Cone NumberField Finset Filter Jets
open Erdos137.Up Calendar
open scoped Classical BigOperators
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
variable {K I : Type} [Field K] [NumberField K] [Fintype I] {N Z G : ℕ}
  (B : Signals I K N Z G)

attribute [local instance] Erdos137.Relative.Reading.finite Erdos137.Relative.Reading.nonempty
open Erdos137.Price Erdos137.Relative.Joint

variable {e : ℝ} {H : B.J × I → ℝ} {f : Parts N Z → Sector}
    {J : Sector} (F : Group B e H f J) (V : Stage K F.work.env) (hV : V.Flat)



local notation "C" => loaded B F V hV

variable [IsGalois ℚ K] [IsTotallyComplex K]
  {M : ℕ} [NeZero M] {ζ : K} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  (Y U : I → Actual K) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t N Z (Y i) (fee i)) (A : Arrangement hζ Y U fee D)
  (cmd : Signals.Commands (loaded B F V hV))
  {v : FinPlace K} {α : ℝ} {L : ScaledModel v B.κ} {W : World L.series}


omit [Fintype I] [IsGalois ℚ K] [IsTotallyComplex K] in
theorem emit_sum {R : Type} [Fintype R] {τ : Gal(K/ℚ)} {m : ℕ} {D : Band}
    {u : ℝ} (p : R → 𝓞 K) (y : R → Observation W)
    (hy : ∀ r, p r ≠ 0 → Emits L W τ J D m u (y r)) :
    Emits L W τ J D m u (fun l w => ∑ r, p r * y r l w) := by
  generalize (univ : Finset R) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .tap World.hasTapMod_zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    by_cases h0 : p i = 0
    · simpa only [h0,zero_mul,zero_add] using ih
    exact .add (.smul (hy i h0) (p i)) ih

theorem mix_emits [L.WindowLaws] (hf : fixed B f)
    (haux : ∃ R : Test K (C).env, cmd.rest = auxiliary B F V hV + R)
    (x : W.Val (fun _ => V.Y))
    (hx : W.Sees ((((C).read hζ Y U fee D A cmd).neutral.scale α).read L) x)
    (g : Gal(K/ℚ)) (l : ↥A.m.s) (i : I)
    (p : B.J × Fin (Calendar.batch G) → 𝓞 K)
    {u : ℝ} (hu : ∀ j, p j ≠ 0 → u ≤ α*H (j.1,i)) (he : e < 1)
    (hh : ∀ t : Parts N Z, ∀ d : ℕ, portion t = 1/(2:ℝ)^d →
      (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop u d ≤ α*B.H) :
    Emits L W g⁻¹ J ((A.m.band l).scale B.κ B.hk) (A.orders i g l) u
      (fun a w => mix B F V i p (x a w)) := by
  refine emit_sum B p (fun j a w => vector B F V (j.1,i) (x a w) j.2) ?_
  intro j hj
  have h₁ := branch B F V hV hζ Y U fee D A cmd hf haux x hx j.1 i j.2
  let L₀ : ScaledModel v (C).κ := L
  letI : L₀.WindowLaws := (inferInstance : L.WindowLaws)
  exact packet_marker hζ Y U fee D A (C) cmd (L:=L₀) (W:=W) x hx j.1 i g l he hh
    (Erdos137.Taps.branch_lower h₁ (hu j hj))

end
end Erdos137.Scalar.Frame.Cold.Shadow
