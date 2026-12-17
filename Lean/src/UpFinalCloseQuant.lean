import UpFinalCloseLinear
import UpFinalCloseStatement

namespace Erdos137.FinalClose

open NumberField Module Filter Finset Real
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.Calibration.Edge
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators Topology

noncomputable section

section Structures

/-- Pre-constructed `Pace` triple `(c, top, R)` independent of `l, y, G, θ`,
carrying all bounds needed by `StageRun`, `cold_selected`, and `change_selected`. -/
structure PaceSetup {F E J : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    (o : Option J → ℕ) (T : Finset (FinPlace E)) (f : FinPlace E → Flag F) (n : ℕ)
    (Δ : Option J → ℝ) (w : ℝ) where
  c : ℝ
  top : Option J → ℝ
  R : ℝ
  hc1 : 1 ≤ c
  hcw : w ≤ c
  hR_nn : 0 ≤ R
  hfl : ∀ v ∈ T, (n : ℝ) / 2 * (f v).w ≤ c
  hΔ : ∀ x, |Δ x| ≤ c
  pace_c : Pace o top R c
  pace_w : Pace o top R w
  pace_1 : Pace o top R 1

def mkPaceSetup {F E J : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Fintype J]
    (o : Option J → ℕ) (T : Finset (FinPlace E)) (f : FinPlace E → Flag F) (n : ℕ)
    (Δ : Option J → ℝ) {w : ℝ} (hw : 1 ≤ w) :
    PaceSetup o T f n Δ w :=
  let h := choose_pace_discount o T f n Δ hw
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1,
    h.choose_spec.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1,
    h.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2⟩

/-- Outer structural obligations discharged by `UpFinalCloseLinear` for a fixed
`StageRoute` / `prepareStages` instance and chosen closed place set `T`. -/
structure StageOuterFacts {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X M Z N : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
    (leaves : ∀ j, LeafData hζ t X Z (V j) (fee j))
    (A : Arrangement hζ V U fee leaves) (o : Option (Whole m k) → ℕ)
    (rows : Whole m k → Coordinates (2 * N) (Whole m k) → E)
    (d : Whole m k → ℕ)
    (H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c))
    (T : Finset (FinPlace E)) : Prop where
  hX1 : 1 ≤ (X : ℝ)
  ht1 : 1 < t
  hT_closed : Carry.Closed T
  hT_base : baseSupport E a ⊆ T
  hT_cost : costSet E M 1 t ⊆ T
  ho : Function.Injective o
  hl_ind : ∀ (σ : Gal(E/ℚ)) (x : ↥A.m.s) (m' : ℕ),
    LinearIndependent E (fun j : Live (graphOrder (N := Coordinates (2 * N) (Whole m k))
      (fun j => A.orders j σ x)) (m' + 1) => graphField rows d H hi j.val)
  hbeta : pureBeta A.m (Fintype.card (Parts X Z)) o (graphField rows d H hi)
      (fun σ x => graphOrder (fun j => A.orders j σ x)) =
    budgetB (Module.finrank ℚ E) (2 * N) (Trace.profile X) (fun j => packet hζ 1 t (U j))
  hb_nn : ∀ j, 0 ≤ (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E

/-- Grid witness for one `(G, p)` supplying all arguments required by `StageRun.staged_of_grid`
and `StageRun.atTime`. -/
structure GridAtTimeWitness {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F E] [Algebra K E]
    [IsGalois ℚ E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X Y N M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j, LeafData hζ t X Y (V j) (fee j)}
    (A : Arrangement hζ V U fee D) (o : Option (Whole m k) → ℕ)
    (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
    (T : Finset (FinPlace E)) (bill : FinPlace E → ℝ)
    (radius C ξ ε' err w : ℝ) (l G y : ℕ) (R : ℝ)
    (k₁ : ℕ) (p : Option (Fin k₁) → Nat.Primes) where
  m₁ : ℕ
  f₁ : ℕ
  hm₁ : NeZero m₁
  hsize : G * (m₁ + f₁) ≤ G ^ 4
  D₀ : ℝ
  width : Fin G → Fin f₁ → ℝ
  hr' : ∀ j i', 0 < width j i' ∧ width j i' ≤ (G : ℝ) / 2
  main : Fin G → Fin m₁ → Fin k₁ → ℝ
  fill : Fin G → Fin f₁ → Fin k₁ → ℝ
  β : Type
  finβ : Finite β
  Late : ∀ u : Fin (G * (m₁ + f₁)), ({j : Fin (G * (m₁ + f₁)) // u < j} → ℝ) → ℝ → Prop
  hLate : ∀ u x', ∀ᶠ θ : ℝ in atTop, Late u x' θ
  δ : Fin G × Fin m₁ → β → Type
  finδ : ∀ u z, Fintype (δ u z)
  d_band : ∀ u, ({j : Fin (G * (m₁ + f₁)) // candidate G m₁ f₁ u < j} → ℝ) → ∀ z, δ u z → Band
  part : ∀ u z, δ u z → Parts X Y
  pick : ∀ x : Fin (G * (m₁ + f₁)) → ℝ,
    (∀ u v, u < v → x u + D₀ ≤ x v) →
    (∀ u, Late u (fun j => x j.val) (-x u)) →
    (∀ j u l', Hits (log (p (some l')).val) ((eps G) ^ 2) (x (candidate G m₁ f₁ (j, u)) - main j u l')) →
    (∀ j u l', Hits (log (p (some l')).val) ((eps G) ^ 2) (x (filler G m₁ f₁ (j, u)) - fill j u l')) →
    ∀ (s : Fin (G * (m₁ + f₁)) → ℕ) (J : Grid G (Fin m₁) t) (Y₁ : Fin (G * (m₁ + f₁)) → Band),
      J.U = univ → J.shift = s ∘ candidate G m₁ f₁ → J.band = Y₁ ∘ candidate G m₁ f₁ →
      J.cover.hi = (p none).val * J.cover.lo → (∀ u, Y₁ u ≤ J.cover) →
      (∀ u v, u ≠ v → Disjoint (Y₁ u : Set ℝ) (Y₁ v : Set ℝ)) →
      (∀ u, (Y₁ u).len = table (fun _ (_ : Fin m₁) => log t) width u) →
      (∀ u, ((p none).val : ℝ) ^ (s u) * (Y₁ u).lo = exp (x u)) →
      (∀ j u, ((p none).val : ℝ) ^ (s (filler G m₁ f₁ (j, u))) *
        (Y₁ (filler G m₁ f₁ (j, u))).hi = exp (x (filler G m₁ f₁ (j, u)) + width j u)) →
      (∀ u, ((p none).val : ℝ) ^ (J.shift u) * (J.band u).lo = exp (x (candidate G m₁ f₁ u))) →
      ∃ u z, StageRun.atTime (a := a) (q := q) (i := i) (o := o) (A := A) hr L P₀ s₀ T bill
        radius C ξ ε' err w l G y R (d_band u (fun j => x j.val) z) (part u z) (-x (candidate G m₁ f₁ u))

/-- Explicit `(atTime + height_grid)` bridge predicate expected from Subagents 1 & 2
at fixed `(rows, d, H, hi, P₀, A, err, T)`.
Independence guarantees:
- `k₁` is independent of `ξ, ε', w, R, l, y, G, θ`;
- `radius, C` depend at most on outer data + `(C₀, b₀)` from `height_grid`, NEVER on `ξ, ε', w, R, l, y, G, θ`;
- `R` (given by `PaceSetup`) is independent of `l, y, G, θ`;
- `y` is chosen once per `l`, independent of `G, θ`;
- `G` is frequent in `atTop` (`∃ᶠ G in atTop`). -/
def GridAtTimeBridge {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X M Z N : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
    (leaves : ∀ j, LeafData hζ t X Z (V j) (fee j))
    (A : Arrangement hζ V U fee leaves) (o : Option (Whole m k) → ℕ)
    (rows : Whole m k → Coordinates (2 * N) (Whole m k) → E)
    (d : Whole m k → ℕ)
    (H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c))
    (P₀ : Joint.Common E) (T : Finset (FinPlace E)) (err : ℝ) : Prop :=
  StageOuterFacts hr a q i hζ V U fee leaves A o rows d H hi T →
  let b₀ := fun j => (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E
  let idx := i ∘ belowPlace (algebraMap K E)
  let fl := mixedFlag a r hr (algebraMap K E q) idx
  let g := scheduled (topRoot (E := E) hr) a idx (2 * N) o
  let s₀ := g.scale (fun w => rawGraph w b₀ rows d H) d 1
  let bill := fun v => D5.localBill b₀ rows d H hi o (fl v)
  let rows₀ := graphRows rows d H hi
  let pout := fun j => packet hζ 1 t (U j)
  let Δ₀ := discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X) pout
  ∃ k₁ : ℕ, ∀ (C₀ : ℝ) (b₀_grid : ℕ), 0 < C₀ →
    ∃ radius C : ℝ, ∀ (ξ ε' : ℝ), 0 < ξ → 0 < ε' →
      ∀ (w : ℝ), 1 ≤ w → ∀ ps : PaceSetup o T fl (2 * N) Δ₀ w,
      ∀ l : ℕ, ∃ y : ℕ, ∃ᶠ G : ℕ in atTop, ∃ p₀ : Nat.Primes,
        ∀ p : Option (Fin k₁) → Nat.Primes,
          (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
            periodTarget G j < log (p j).val ∧ log (p j).val < periodTarget G j + 1 ∧
            Carry.support T < (p j).val) →
          CanPlace univ p ((eps G) ^ 2) (exp ((b₀_grid : ℝ) * (log G) ^ 2)) →
          4 ≤ G → (eps G) ^ 2 ≤ 1 → log t ≤ (G : ℝ) / 2 → (G : ℝ) ^ 6 ≤ log (p none).val →
          Nonempty (GridAtTimeWitness hr a q i A o rows₀ P₀ s₀ T bill radius C ξ ε' err w l G y ps.R k₁ p)

/-- Direct `Staged`-level bridge predicate (if `Staged` is supplied directly without going through
`GridAtTimeBridge`), still preserving all quantifier-independence invariants. -/
def StagedBridge {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    {X M Z N : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
    {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
    (leaves : ∀ j, LeafData hζ t X Z (V j) (fee j))
    (A : Arrangement hζ V U fee leaves) (o : Option (Whole m k) → ℕ)
    (rows : Whole m k → Coordinates (2 * N) (Whole m k) → E)
    (d : Whole m k → ℕ)
    (H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
    (hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c))
    (P₀ : Joint.Common E) (T : Finset (FinPlace E)) (err : ℝ) : Prop :=
  StageOuterFacts hr a q i hζ V U fee leaves A o rows d H hi T →
  let b₀ := fun j => (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E
  let idx := i ∘ belowPlace (algebraMap K E)
  let fl := mixedFlag a r hr (algebraMap K E q) idx
  let g := scheduled (topRoot (E := E) hr) a idx (2 * N) o
  let s₀ := g.scale (fun w => rawGraph w b₀ rows d H) d 1
  let bill := fun v => D5.localBill b₀ rows d H hi o (fl v)
  let rows₀ := graphRows rows d H hi
  let pout := fun j => packet hζ 1 t (U j)
  let Δ₀ := discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X) pout
  ∃ radius C : ℝ, ∀ (ξ ε' : ℝ), 0 < ξ → 0 < ε' →
    ∀ (w : ℝ), 1 ≤ w → ∀ ps : PaceSetup o T fl (2 * N) Δ₀ w,
    ∀ l : ℕ, ∃ y : ℕ, ∃ᶠ G : ℕ in atTop,
      StageRun.Staged (a := a) (q := q) (i := i) (o := o) (A := A) hr rows₀ P₀ s₀ T bill
        radius C ξ ε' err w l G y ps.R

end Structures

section QuantifierReduction

set_option linter.unusedSectionVars false

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
  {X Y N M : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ j, LeafData hζ t X Y (V j) (fee j)}
  (A : Arrangement hζ V U fee D) (o : Option (Whole m k) → ℕ)
  (L : GraphIndex (Whole m k) (Coordinates (2 * N) (Whole m k)) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
  (P₀ : Joint.Common E) (s₀ : GraphScale (Whole m k) (Whole m k))
  (T : Finset (FinPlace E)) (bill : FinPlace E → ℝ)

/-- Convert a `GridAtTimeWitness` at `(G, p)` into `StageRun.Staged` via `StageRun.staged_of_grid`. -/
theorem staged_of_grid_witness {radius C ξ ε' err w R : ℝ} {l G y k₁ b₀ : ℕ}
    {p : Option (Fin k₁) → Nat.Primes}
    (hG : 4 ≤ G) (hcan : CanPlace univ p ((eps G) ^ 2) (exp ((b₀ : ℝ) * (log G) ^ 2)))
    (hd : (eps G) ^ 2 ≤ 1) (ht : 1 < t) (hw : log t ≤ (G : ℝ) / 2)
    (hs : (G : ℝ) ^ 6 ≤ log (p none).val)
    (W : GridAtTimeWitness hr a q i A o L P₀ s₀ T bill radius C ξ ε' err w l G y R k₁ p) :
    StageRun.Staged (a := a) (q := q) (i := i) (o := o) (A := A) hr L P₀ s₀ T bill
      radius C ξ ε' err w l G y R := by
  let := W.hm₁
  let := W.finβ
  let := W.finδ
  exact StageRun.staged_of_grid (F := F) (K := K) (a := a) (q := q) (i := i) (o := o) (A := A)
    hr L P₀ s₀ T bill radius C ξ ε' err w (D₀ := W.D₀) (B₀ := exp ((b₀ : ℝ) * (log G) ^ 2))
    (η := (eps G) ^ 2) (p := p) (R := R) l y
    hG W.hsize hcan hd ht hw hs W.width W.hr' W.main W.fill W.Late W.hLate W.δ
    W.d_band W.part W.pick

/-- Combine `height_grid_ready` with a frequent-in-`G` family of `GridAtTimeWitness`es
to produce `∃ᶠ G in atTop, StageRun.Staged ...` for fixed `(l, y, R)`. -/
theorem frequently_staged_of_height_grid {radius C ξ ε' err w R : ℝ} {l y k₁ : ℕ}
    (ht : 1 < t) {C₀ : ℝ} {b₀ : ℕ}
    (hGrid : ∀ᶠ G : ℕ in atTop, ∀ p₀ : Nat.Primes, ∃ p : Option (Fin k₁) → Nat.Primes,
      (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
        periodTarget G j < log (p j).val ∧ log (p j).val < periodTarget G j + 1 ∧
        Carry.support T < (p j).val) ∧
      CanPlace univ p ((eps G) ^ 2) (exp ((b₀ : ℝ) * (log G) ^ 2)) ∧
      4 ≤ G ∧ (eps G) ^ 2 ≤ 1 ∧ log t ≤ (G : ℝ) / 2 ∧ (G : ℝ) ^ 6 ≤ log (p none).val)
    (hFreq : ∃ᶠ G : ℕ in atTop, ∃ p₀ : Nat.Primes,
      ∀ p : Option (Fin k₁) → Nat.Primes,
        (∀ j, p j ≠ p₀ ∧ Eligible E C₀ (p j) ∧
          periodTarget G j < log (p j).val ∧ log (p j).val < periodTarget G j + 1 ∧
          Carry.support T < (p j).val) →
        CanPlace univ p ((eps G) ^ 2) (exp ((b₀ : ℝ) * (log G) ^ 2)) →
        4 ≤ G → (eps G) ^ 2 ≤ 1 → log t ≤ (G : ℝ) / 2 → (G : ℝ) ^ 6 ≤ log (p none).val →
        Nonempty (GridAtTimeWitness hr a q i A o L P₀ s₀ T bill radius C ξ ε' err w l G y R k₁ p)) :
    ∃ᶠ G : ℕ in atTop,
      StageRun.Staged (a := a) (q := q) (i := i) (o := o) (A := A) hr L P₀ s₀ T bill
        radius C ξ ε' err w l G y R := by
  refine (hFreq.and_eventually hGrid).mono ?_
  rintro G ⟨⟨p₀, hp₀⟩, hg⟩
  obtain ⟨p, hp, hcan, hG4, heps, hGt, hsp⟩ := hg p₀
  obtain ⟨W⟩ := hp₀ p hp hcan hG4 heps hGt hsp
  exact staged_of_grid_witness hr a q i hζ A o L P₀ s₀ T bill hG4 hcan heps ht hGt hsp W

end QuantifierReduction

section RouteReduction

variable {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
  [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
  {r : 𝓞 F} (hr : r ^ 2 = 3) (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
  {X M Z N : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M) {t : ℝ}
  {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
  (V U : Whole m k → Actual E) (fee : Whole m k → ℝ)
  (leaves : ∀ j, LeafData hζ t X Z (V j) (fee j))
  (A : Arrangement hζ V U fee leaves) (o : Option (Whole m k) → ℕ)
  (rows : Whole m k → Coordinates (2 * N) (Whole m k) → E)
  (d : Whole m k → ℕ)
  (H : Coordinates (2 * N) (Whole m k) → Coordinates (2 * N) (Whole m k) → 𝓞 E)
  (hi : ∀ j c, IsIntegral ℤ ((d j : E) * rows j c))
  (P₀ : Joint.Common E) (T : Finset (FinPlace E)) (err : ℝ)

/-- Reduction `GridAtTimeBridge + height_grid_ready + staged_of_grid → StagedBridge`. -/
theorem stagedBridge_of_gridBridge
    (hB : GridAtTimeBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err) :
    StagedBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err := by
  intro facts
  obtain ⟨k₁, hk₁⟩ := hB facts
  obtain ⟨C₀, b₀_grid, hC₀, hGrid⟩ := height_grid_ready E k₁ facts.ht1 (Carry.support T)
  obtain ⟨radius, C, hrad⟩ := hk₁ C₀ b₀_grid hC₀
  refine ⟨radius, C, fun ξ ε' hξ hε' w hw ps l => ?_⟩
  obtain ⟨y, hy⟩ := hrad ξ ε' hξ hε' w hw ps l
  exact ⟨y, frequently_staged_of_height_grid hr a q i hζ A o (graphRows rows d H hi) P₀ _ T _
    facts.ht1 hGrid hy⟩

/-- Reduction `StagedBridge → StageRun.GraphTrials` (preserving independence of `radius, C`
from `ξ, ε', w, l`, independence of `R` from `l`, and `y` + `∃ᶠ G in atTop` for each `l`). -/
theorem graphTrials_of_stagedBridge
    (facts : StageOuterFacts hr a q i hζ V U fee leaves A o rows d H hi T)
    (hS : StagedBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err) :
    StageRun.GraphTrials (a := a) (q := q) (i := i) (o := o) (A := A) hr P₀ T err rows d H hi := by
  obtain ⟨radius, C, hrad⟩ := hS facts
  refine ⟨radius, C, fun ξ ε' hξ hε' w hw => ?_⟩
  let idx := i ∘ belowPlace (algebraMap K E)
  let fl := mixedFlag a r hr (algebraMap K E q) idx
  let pout := fun j => packet hζ 1 t (U j)
  let Δ₀ := discountDepth (2 * N) (Module.finrank ℚ E) (Trace.profile X) pout
  let ps := mkPaceSetup o T fl (2 * N) Δ₀ hw
  refine ⟨ps.R, fun l => hrad ξ ε' hξ hε' w hw ps l⟩

/-- Reduction `GridAtTimeBridge → StageRun.GraphTrials`. -/
theorem graphTrials_of_gridBridge
    (facts : StageOuterFacts hr a q i hζ V U fee leaves A o rows d H hi T)
    (hB : GridAtTimeBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err) :
    StageRun.GraphTrials (a := a) (q := q) (i := i) (o := o) (A := A) hr P₀ T err rows d H hi :=
  graphTrials_of_stagedBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err facts
    (stagedBridge_of_gridBridge hr a q i hζ V U fee leaves A o rows d H hi P₀ T err hB)

end RouteReduction

section StageRouteClosure

open Erdos364.Relative

set_option quotPrecheck false
set_option maxHeartbeats 400000 in
/-- Reduction from a family of `GridAtTimeBridge` witnesses (on the `StageRoute` layouts)
to `Up.prepareStages`, discharging all outer structural obligations (`StageOuterFacts`)
via `UpFinalCloseLinear`. -/
theorem prepareStages_of_gridBridge
    {F K E : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra F K] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [IsGalois ℚ K] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
    {r : 𝓞 F} (hr : r ^ 2 = 3) (hF : Module.finrank ℚ F = 2)
    (a : ℕ) (x : K) (i : FinitePlace K → Fin 12)
    {X M Z r₀ b k w : ℕ} [NeZero M] {ζ : E} (hζ : IsPrimitiveRoot ζ M)
    (hm : M.Prime) (hf : (X : ℝ) < M - 1) {t : ℝ}
    {p : (Cyclotomic.family hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x))).Table}
    {Q : Boards hζ hm hf hF X Z}
    (d₀ : Display hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x)) r₀ b True p Q)
    (hw : 2 * Z ≤ k * w) (ht : (X : ℝ) < t) (hX : 9 ≤ X)
    (P : Frame.Layout (Z := Z) (Y := (X : ℝ)) (h := fun j : Clusters hζ => j.val)
      (hm := hm) (hf := hf)
      (Cyclotomic.family hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x))) Q r₀ b w k t
      (Frame.mainMeter (2 * (r₀ * b)) (algebraMap F E (r : F)))
      (Frame.mainMeter_det (topRoot (E := E) hr) (2 * (r₀ * b))))
    (fee : Frame.Inputs (Cyclotomic.family hζ hm hf hF X (markMatrix (algebraMap K E x)) (mark_nonzero (algebraMap K E x)))
      r₀ (2 * (r₀ * b)) k → ℝ)
    (hBridge :
      let y₀ := algebraMap K E x
      let C₀ := Cyclotomic.family hζ hm hf hF X (markMatrix y₀) (mark_nonzero y₀)
      let act₀ := fun j (b' : C₀.J j) => baseEquiv hF ((C₀.slice j).label b')
      let n₀ := 2 * (r₀ * b)
      let V₀ := entry hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
      let U₀ := exitRow hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
      ∀ leaves : ∀ j, LeafData hζ t X Z (V₀ j) (fee j),
      ∀ᶠ l_row in atTop,
      ∀ (d : Frame.Inputs C₀ r₀ n₀ k → ℕ)
        (H : Coordinates n₀ (Frame.Inputs C₀ r₀ n₀ k) → Coordinates n₀ (Frame.Inputs C₀ r₀ n₀ k) → 𝓞 E),
        (∀ j, 0 < d j) →
        ∀ hi : ∀ j c, IsIntegral ℤ ((d j : E) * Frame.rows P l_row j c),
        ∀ (P₀ : Joint.Common E) (A : Arrangement hζ V₀ U₀ fee leaves) (η : ℝ), 0 < η →
        ∀ (T : Finset (FinPlace E)),
          baseSupport E a ⊆ T → costSet E M 1 t ⊆ T → Carry.Closed T →
          GridAtTimeBridge hr a x i hζ V₀ U₀ fee leaves A (Frame.sequence (hu := topRoot (E := E) hr) P)
            (Frame.rows P l_row) d H hi P₀ T η) :
    let y₀ := algebraMap K E x
    let C₀ := Cyclotomic.family hζ hm hf hF X (markMatrix y₀) (mark_nonzero y₀)
    let act₀ := fun j (b' : C₀.J j) => baseEquiv hF ((C₀.slice j).label b')
    let n₀ := 2 * (r₀ * b)
    let V₀ := entry hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
    let U₀ := exitRow hζ hm hf C₀ (fun j => j.val) act₀ Q r₀ n₀ w k t
    prepareStages hr a x i hζ (t := t) (X := X) (Z := Z) V₀ U₀ fee (r₀ * b)
      (Frame.sequence (hu := topRoot (E := E) hr) P) (Frame.rows P) := by
  intro y₀ C₀ act₀ n₀ V₀ U₀ leaves
  filter_upwards [hBridge leaves] with l_row hl_row
  intro d H hd hi P₀ A η hη B
  obtain ⟨T, hBT, hST, hTcl⟩ := closed_superset_with B (baseSupport E a ∪ costSet E M 1 t)
  have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have ht1 : 1 < t := hX1.trans_lt ht
  have facts : StageOuterFacts hr a x i hζ V₀ U₀ fee leaves A
      (Frame.sequence (hu := topRoot (E := E) hr) P) (Frame.rows P l_row) d H hi T :=
    { hX1 := hX1
      ht1 := ht1
      hT_closed := hTcl
      hT_base := subset_union_left.trans hST
      hT_cost := subset_union_right.trans hST
      ho := frame_sequence_injective (hu := topRoot (E := E) hr) P
      hl_ind := by
        have hl_raw := frame_graph_linearIndependent (hu := topRoot (E := E) hr) d₀ hw ht.le P l_row
          fee leaves A d H hi hd
        intro σ x' m'
        convert hl_raw σ x' m' using 0
        exact iff_of_eq (by convert rfl)
      hbeta := by
        have hb_raw := frame_pure_beta (hu := topRoot (E := E) hr) d₀ hw ht.le hX1 P l_row
          fee leaves A d H hi hd
        convert hb_raw using 0
        dsimp only [y₀, C₀, act₀, n₀, U₀]
        refine iff_of_eq (congrArg₂ (· = ·) (by convert rfl) (by convert rfl))
      hb_nn := fun j => packet_b_nonneg A j }
  refine ⟨T, hBT, ?_⟩
  exact graphTrials_of_gridBridge hr a x i hζ V₀ U₀ fee leaves A
    (Frame.sequence (hu := topRoot (E := E) hr) P) (Frame.rows P l_row) d H hi P₀ T η facts
    (hl_row d H hd hi P₀ A η hη T facts.hT_base facts.hT_cost facts.hT_closed)

/-- Full closure predicate across all `StageRoute` parameters. Any proof of `GlobalGridBridge`
(from Subagents 1 & 2) immediately yields `Up.StageRoute` and the full Erdős 137 theorem. -/
def GlobalGridBridge : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois ℚ K] [IsTotallyComplex K] [IsTotallyReal F]
    [IsGalois F K] {r : 𝓞 F} (hr : r ^ 2 = 3) (hF : Module.finrank ℚ F = 2)
    (a : ℕ) (q : K) (i : FinitePlace K → Fin 12)
    (s : Finset (FinitePlace K)),
    (∀ v : FinitePlace K, v ∉ s → v q ≤ 1) →
    (∀ x : Fin 2 → K, x 0 ≠ 0 → x 1 = x 0 * q →
      ∀ v, (mixedFlag a r hr q i v).Fits r v x) →
    StableBase F a q i →
    ∀ (X : ℕ), 9 ≤ X → ∀ (ε : ℝ), 0 < ε →
    ∀ (c : Choice K X ε) [NeZero c.M]
      {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra K E]
      [IsScalarTower F K E] [IsGalois ℚ E] [IsGalois F E] [IsTotallyComplex E]
      (ζ : E) (hζ : IsPrimitiveRoot ζ c.M), IntermediateField.adjoin K ({ζ} : Set E) = ⊤ →
    let : DecidableEq (Clusters hζ) := Classical.typeDecidableEq _
    let u := algebraMap F E (r : F)
    let y := algebraMap K E q
    let C := Cyclotomic.family hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y)
    let act := fun j (b : C.J j) => baseEquiv hF ((C.slice j).label b)
    ∀ k b z Z w : ℕ, 0 < k → 0 < 2 * (c.r * b) → 0 < z → Z + 1 = 2 ^ z →
      32 * (c.r * b) ≤ Z → 2 * Z ≤ k * w →
      ∀ p, ∀ Q : Boards hζ c.prime c.far hF X Z,
        BuiltDisplay hζ c.prime c.far hF X (markMatrix y) (mark_nonzero y) c.r b True p Q →
      ∀ t : ℝ, (X : ℝ) < t →
      let n := 2 * (c.r * b)
      let S := sheet hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
        (smallLeaves (Bool × Cell X) Z)
      ∀ P : Frame.Layout (Z := Z) (Y := (X : ℝ)) (h := fun i : Clusters hζ => i.val)
        (hm := c.prime) (hf := c.far) C Q c.r b w k t
        (Frame.mainMeter n u) (Frame.mainMeter_det (topRoot (E := E) hr) n),
      let R := entry hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      let W := exitRow hζ c.prime c.far C (fun i => i.val) act Q c.r n w k t
      ∀ (leaves : ∀ j, LeafData hζ t X Z (R j) (S.leaf j)),
      ∀ᶠ l_row in atTop,
      ∀ (d : Frame.Inputs C c.r n k → ℕ)
        (H : Coordinates n (Frame.Inputs C c.r n k) → Coordinates n (Frame.Inputs C c.r n k) → 𝓞 E),
        (∀ j, 0 < d j) →
        ∀ hi : ∀ j c', IsIntegral ℤ ((d j : E) * Frame.rows P l_row j c'),
        ∀ (P₀ : Joint.Common E) (A : Arrangement hζ R W S.leaf leaves) (η : ℝ), 0 < η →
        ∀ (T : Finset (FinPlace E)),
          baseSupport E a ⊆ T → costSet E c.M 1 t ⊆ T → Carry.Closed T →
          GridAtTimeBridge hr a q i hζ R W S.leaf leaves A
            (Frame.sequence (hu := topRoot (E := E) hr) P) (Frame.rows P l_row) d H hi P₀ T η

set_option maxHeartbeats 400000 in
/-- Reduction `GlobalGridBridge → Up.StageRoute`. -/
theorem stageRoute_of_gridBridge (h : GlobalGridBridge) : Erdos137.Up.StageRoute := by
  intro F K _ _ _ _ _ _ _ _ _ r hr hF a q i s hs hf stable X hX ε hε c _ E _ _ _ _ _ _ _ _
    ζ hζ hg instClusters u y C act k b z Z w hk hn hz hdz hlz hw p Q hQ t ht n S P R W
  exact prepareStages_of_gridBridge hr hF a q i hζ c.prime c.far hQ.display hw ht hX P S.leaf
    (h hr hF a q i s hs hf stable X hX ε hε c ζ hζ hg k b z Z w hk hn hz hdz hlz hw p Q hQ t ht P)

/-- Unconditional Erdős 137 conclusion conditional only on `GlobalGridBridge`. -/
theorem negative_of_gridBridge (h : GlobalGridBridge) :
    ¬ ∃ k : ℕ, 3 ≤ k ∧ ∃ n : ℕ, Powerful (∏ x ∈ Finset.Ioc n (n + k), x) :=
  Erdos137.negative_of_stages (stageRoute_of_gridBridge h)

/-- Formal Conjectures `@[question]` negative answer conditional only on `GlobalGridBridge`. -/
theorem formalConjectures_negative_of_gridBridge (h : GlobalGridBridge) :
    ¬ formalConjectures_erdos_137_question :=
  formalConjectures_negative_of_stages (stageRoute_of_gridBridge h)

end StageRouteClosure

end

end Erdos137.FinalClose

#print axioms Erdos137.FinalClose.mkPaceSetup
#print axioms Erdos137.FinalClose.staged_of_grid_witness
#print axioms Erdos137.FinalClose.frequently_staged_of_height_grid
#print axioms Erdos137.FinalClose.stagedBridge_of_gridBridge
#print axioms Erdos137.FinalClose.graphTrials_of_stagedBridge
#print axioms Erdos137.FinalClose.graphTrials_of_gridBridge
#print axioms Erdos137.FinalClose.prepareStages_of_gridBridge
#print axioms Erdos137.FinalClose.stageRoute_of_gridBridge
#print axioms Erdos137.FinalClose.negative_of_gridBridge
#print axioms Erdos137.FinalClose.formalConjectures_negative_of_gridBridge
