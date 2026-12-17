import UpChebPriceRoute
import UpJetGridStage
import UpChebMetricDiscount

namespace Erdos137.FinalClose

open NumberField Module Filter Finset Real
open Erdos137.Scalar Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Scalar.Sink.Cyclotomic Erdos137.Shift.Band Erdos137.Price Erdos137.Scalar.Frame
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.Calibration.Edge
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos364 Erdos364.Relative Erdos364.Stability Erdos364.CoverField Erdos364.Quadratic
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open scoped Classical BigOperators Topology MatrixOrder ComplexOrder

noncomputable section

section FrameObligations

variable {E F : Type} [Field E] [NumberField E] {M X Z r q : ℕ} [NeZero M]
  {ζ : E} {hζ : IsPrimitiveRoot ζ M} {hm : M.Prime} {hf : (X : ℝ) < M - 1}
  [Field F] [NumberField F] [Algebra F E]
  [IsGalois ℚ E] [IsGalois F E] {hF : Module.finrank ℚ F = 2}
  {Y : ℝ} {A : Gal(E/F) × Bool → Matrix (Fin 2) (Fin 2) E} {hd : ∀ j, (A j).det ≠ 0}
  {p : (family hζ hm hf hF Y A hd).Table} {Q : Boards hζ hm hf hF Y Z}
  (d : Display hζ hm hf hF Y A hd r q True p Q)
  {w k : ℕ} (hw : 2 * Z ≤ k * w) {t : ℝ} (ht : (X : ℝ) ≤ t) (hx : 1 ≤ (X : ℝ))
  {u : E} {hu : u ^ 2 = 3}
  (P : Layout (family hζ hm hf hF Y A hd) Q r q w k t
    (mainMeter (2 * (r * q)) u) (mainMeter_det hu (2 * (r * q))))

/-- `Frame.sequence` is unconditionally injective for any `Frame.Layout`. -/
theorem frame_sequence_injective :
    Function.Injective (Frame.sequence (hu := hu) P) :=
  Frame.sequence_injective (hu := hu) P

set_option maxHeartbeats 1200000 in
include d hw ht in
/-- Linear independence of the live `graphField` rows built from `Frame.rows P l`,
for every row-index `l : ℕ` (uniformly in `l`, `fee`, `D`, `a`, `z`, `B`, `σ`, `x`, `m'`). -/
theorem frame_graph_linearIndependent (l : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2 * (r * q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i : E) * Frame.rows P l i j)), (∀ i, 0 < z i) →
    ∀ (σ : Gal(E/ℚ)) (x : ↥a.m.s) (m' : ℕ),
      LinearIndependent E (fun i : Live (graphOrder (N := Coordinates n J) (fun j => a.orders j σ x)) (m' + 1) =>
        graphField (Frame.rows P l) z B hi i.val) := by
  intro C act n V U J fee D a z B hi hz σ x m'
  have hv := a.m.ge x x.property
  have ht' : x.val < t := (a.m.lt _ x.property).trans_le (a.m.top _ x.property)
  have hc := counted d w k t ht σ (zero_lt_one.trans_le hv)
  have he : (fun i => a.orders i σ x) = (fun i => cutVal t σ x (V i)) := by
    funext i
    have hs := a.orders_spec i σ x (u := x) ⟨le_rfl, a.m.lt _ x.property⟩
    exact Nat.cast_injective (R := ℝ) (hs.trans ((hc i).1.trans (ite_eq_left ht')).symm)
  rw [he]
  exact ((actual_pivots (hu := hu) d hw ht P l σ hv m').graph z B hi hz
    (sequence_injective (hu := hu) P)).2.1

set_option maxHeartbeats 1200000 in
include d hw ht in
/-- Eventually in `l` (`∀ᶠ l in atTop`), the live `graphField` rows built from `Frame.rows P l`
are `E`-linearly independent. -/
theorem frame_graph_linearIndependent_eventually :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2 * (r * q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    ∀ᶠ l in atTop,
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i : E) * Frame.rows P l i j)), (∀ i, 0 < z i) →
    ∀ (σ : Gal(E/ℚ)) (x : ↥a.m.s) (m' : ℕ),
      LinearIndependent E (fun i : Live (graphOrder (N := Coordinates n J) (fun j => a.orders j σ x)) (m' + 1) =>
        graphField (Frame.rows P l) z B hi i.val) :=
  Filter.Eventually.of_forall fun l => frame_graph_linearIndependent (hu := hu) d hw ht P l

set_option maxHeartbeats 1200000 in
include d hw ht hx in
/-- Exact `pureBeta` identity for `graphField (Frame.rows P l) z B hi`, uniformly for every `l : ℕ`. -/
theorem frame_pure_beta (l : ℕ) :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2 * (r * q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    let o := Frame.sequence (hu := hu) P
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i : E) * Frame.rows P l i j)), (∀ i, 0 < z i) →
    pureBeta a.m (Fintype.card (Parts X Z)) o (graphField (Frame.rows P l) z B hi)
      (fun σ x => graphOrder (fun i => a.orders i σ x)) =
      budgetB (Module.finrank ℚ E) n (Trace.profile X) (fun j => packet hζ 1 t (U j)) :=
  Frame.pure_beta (hu := hu) d hw ht hx P l

set_option maxHeartbeats 2400000 in
include d hw ht hx in
/-- Eventually in `l` (`∀ᶠ l in atTop`), the `pureBeta` identity holds for `Frame.rows P l`. -/
theorem frame_pure_beta_eventually :
    let C := family hζ hm hf hF Y A hd
    let act := fun i (j : C.J i) => baseEquiv hF ((C.slice i).label j)
    let n := 2 * (r * q)
    let V := Erdos137.Up.entry hζ hm hf C (fun i => i.val) act Q r n w k t
    let U := exitRow hζ hm hf C (fun i => i.val) act Q r n w k t
    let J := Inputs C r n k
    let o := Frame.sequence (hu := hu) P
    ∀ᶠ l in atTop,
    ∀ (fee : J → ℝ) (D : ∀ i, LeafData hζ t X Z (V i) (fee i))
      (a : Arrangement hζ V U fee D)
      (z : J → ℕ) (B : Coordinates n J → Coordinates n J → 𝓞 E)
      (hi : ∀ i j, IsIntegral ℤ ((z i : E) * Frame.rows P l i j)), (∀ i, 0 < z i) →
    pureBeta a.m (Fintype.card (Parts X Z)) o (graphField (Frame.rows P l) z B hi)
      (fun σ x => graphOrder (fun i => a.orders i σ x)) =
      budgetB (Module.finrank ℚ E) n (Trace.profile X) (fun j => packet hζ 1 t (U j)) :=
  Filter.Eventually.of_forall fun l => frame_pure_beta (hu := hu) d hw ht hx P l

end FrameObligations

section FrameBounds

variable {E I G : Type} [Field E] [NumberField E] [Fintype I] {X M Z r q : ℕ}
  {F : Family G E I X} {Y : ℝ} {h : I → (ZMod M)ˣ} {hm : M.Prime} {hf : (X : ℝ) < M - 1}
  {Q : ∀ i, Lines (F.J i) (orbit hm hf (h i)) Y Z} {w k : ℕ} {t : ℝ}
  {u : E} {hu : u ^ 2 = 3}
  (P : Layout F Q r q w k t (mainMeter (2 * (r * q)) u) (mainMeter_det hu (2 * (r * q))))

/-- Archimedean cost bound on `Frame.rows P l`: holds `∀ᶠ l in atTop`. -/
theorem frame_row_cost :
    ∀ᶠ l in atTop, ∀ v a,
      cost v (blocks (Inputs F r (2 * (r * q)) k) (mainMeter (2 * (r * q)) u v))
        (Frame.rows P l a) ≤ ceiling F r k :=
  Frame.row_cost P

/-- PosSemidef target-frame bound on `Frame.rows P l`: holds `∀ᶠ l in atTop`. -/
theorem frame_rows_psd :
    ∀ᶠ l in atTop, ∀ v,
      let n := 2 * (r * q)
      let R := targetRows v (budget F r k n) (Frame.rows P l)
      (blockForm n (Inputs F r n k) (split u) v - R.conjTranspose * R).PosSemidef :=
  Frame.rows_frame hu P

end FrameBounds

section MetricChecks

theorem packet_b_nonneg {α : Type} [Fintype α] {m : α → ℕ} {k : ℕ}
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] [IsTotallyComplex E]
    {X Y M : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
    {D : ∀ j : Whole m k, LeafData hζ t X Y (V j) (fee j)}
    (A : Arrangement hζ V U fee D) (j : Whole m k) :
    0 ≤ (packet hζ 1 t (V j)).B / Erdos364.Stability.degree E :=
  StageRun.packet_nonneg (A := A) j

/-- Construct `(c, top, R)` from `(o, T, f, n, Δ, w)` independently of `l, y, G, θ`,
giving `Pace o top R c`, `Pace o top R w`, `Pace o top R 1`, `0 ≤ R`, `1 ≤ c`, `w ≤ c`,
the flag-width bounds on `T`, and the `discountDepth` bounds for `change_selected`. -/
theorem choose_pace_discount {F E J : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Fintype J]
    (o : Option J → ℕ) (T : Finset (FinPlace E)) (f : FinPlace E → Flag F) (n : ℕ)
    (Δ : Option J → ℝ) {w : ℝ} (hw : 1 ≤ w) :
    ∃ (c : ℝ) (top : Option J → ℝ) (R : ℝ),
      1 ≤ c ∧ w ≤ c ∧ 0 ≤ R ∧
      (∀ v ∈ T, (n : ℝ) / 2 * (f v).w ≤ c) ∧
      (∀ x, |Δ x| ≤ c) ∧
      Pace o top R c ∧ Pace o top R w ∧ Pace o top R 1 := by
  let d : FinPlace E → ℝ := fun v => (n : ℝ) / 2 * (f v).w
  have hd_nn : ∀ v, 0 ≤ d v := fun v => mul_nonneg (by positivity) (f v).w_nonneg
  let c : ℝ := w + (∑ v ∈ T, d v) + ∑ x, |Δ x|
  have hsum_d : 0 ≤ ∑ v ∈ T, d v := sum_nonneg fun v _ => hd_nn v
  have hsum_Δ : 0 ≤ ∑ x, |Δ x| := sum_nonneg fun x _ => abs_nonneg _
  have hw_le : w ≤ c := by dsimp [c]; linarith
  have h1_le : 1 ≤ c := hw.trans hw_le
  have hc_nn : 0 ≤ c := zero_le_one.trans h1_le
  obtain ⟨top, R, hp⟩ := choose_pace o hc_nn
  have hR_nn : 0 ≤ R := by linarith only [hp.nn, hp.lo none, hp.hi none]
  refine ⟨c, top, R, h1_le, hw_le, hR_nn, ?_, ?_, hp, hp.mono (zero_le_one.trans hw) hw_le,
    hp.mono zero_le_one h1_le⟩
  · intro v hv
    have hle := single_le_sum (f := d) (fun u _ => hd_nn u) hv
    dsimp [c, d] at hle ⊢
    linarith
  · intro x
    have hle := single_le_sum (f := fun y => |Δ y|) (fun y _ => abs_nonneg _) (mem_univ x)
    dsimp [c] at hle ⊢
    linarith

/-- Enlarge `B : Finset (FinPlace E)` to a `Carry.Closed` superset `T` containing an extra
finset `S₀` (e.g. `baseSupport E a ∪ costSet E M 1 t`). -/
theorem closed_superset_with {K : Type} [Field K] [NumberField K]
    (B S₀ : Finset (FinPlace K)) :
    ∃ T : Finset (FinPlace K), B ⊆ T ∧ S₀ ⊆ T ∧ Carry.Closed T := by
  obtain ⟨T, hsub, hcl, _⟩ := Carry.closed_superset (B ∪ S₀)
  exact ⟨T, subset_union_left.trans hsub, subset_union_right.trans hsub, hcl⟩

/-- Strengthening of `height_grid` that additionally provides the eventual grid bounds
needed by `StageRun.staged_of_grid` (`4 ≤ G`, `(eps G)^2 ≤ 1`, `log t ≤ (G:ℝ)/2`,
`(G:ℝ)^6 ≤ log (p none).val`) and avoidance of any threshold `M_bound` (`∀ i, M_bound < (p i).val`). -/
theorem height_grid_ready (K : Type) [Field K] [NumberField K] (k₁ : ℕ)
    {t : ℝ} (ht : 1 < t) (M_bound : ℕ) :
    ∃ (C₀ : ℝ) (b₀ : ℕ), 0 < C₀ ∧
    ∀ᶠ G : ℕ in atTop, ∀ p₀ : Nat.Primes, ∃ p : Option (Fin k₁) → Nat.Primes,
      (∀ i, p i ≠ p₀ ∧ Eligible K C₀ (p i) ∧
        periodTarget G i < log (p i).val ∧ log (p i).val < periodTarget G i + 1 ∧
        M_bound < (p i).val) ∧
      CanPlace univ p ((eps G) ^ 2) (exp ((b₀ : ℝ) * (log G) ^ 2)) ∧
      4 ≤ G ∧ (eps G) ^ 2 ≤ 1 ∧ log t ≤ (G : ℝ) / 2 ∧ (G : ℝ) ^ 6 ≤ log (p none).val := by
  obtain ⟨C₀, b₀, hC₀, hGrid⟩ := height_grid K k₁ ht
  refine ⟨C₀, b₀, hC₀, ?_⟩
  let L₀ : ℝ := max (log (max (M_bound : ℝ) 1)) 1
  have hlog8 : ∀ᶠ G : ℕ in atTop, L₀ ≤ (log G) ^ 8 :=
    ((tendsto_pow_atTop (by decide : 8 ≠ 0)).comp go).eventually (eventually_ge_atTop L₀)
  have hG6 : ∀ᶠ G : ℕ in atTop, L₀ ≤ (G : ℝ) ^ 6 :=
    ((tendsto_pow_atTop (by decide : 6 ≠ 0)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop L₀)
  have heps : ∀ᶠ G : ℕ in atTop, (eps G) ^ 2 ≤ 1 := by
    have htend : Tendsto (fun G => (eps G) ^ 2) atTop (𝓝 0) := by
      simpa using eps_zero.pow 2
    exact (htend.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => h.le
  have hGt : ∀ᶠ G : ℕ in atTop, log t ≤ (G : ℝ) / 2 :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * log t)) |>.mono
      fun G h => by linarith
  filter_upwards [hGrid, eventually_ge_atTop 4, heps, hGt, hlog8, hG6,
    go.eventually (eventually_ge_atTop 1)] with G hg hG4 hepsG hGtG hl8 h6 hl1 p₀
  obtain ⟨p, hp, hcan⟩ := hg p₀
  refine ⟨p, ?_, hcan.1, hG4, hepsG, hGtG, (hp none).2.2.1.le⟩
  intro j
  refine ⟨(hp j).1, (hp j).2.1, (hp j).2.2.1, (hp j).2.2.2, ?_⟩
  have hper : L₀ ≤ periodTarget G j := by
    cases j with
    | none => exact h6
    | some s =>
      have hs1 : (1 : ℝ) ≤ (s.val + 1 : ℝ) := by exact_mod_cast Nat.succ_pos s.val
      have hl_nn : 0 ≤ (log G) ^ 8 := by positivity
      exact hl8.trans (le_mul_of_one_le_left hl_nn hs1)
  have hlog_lt : log (max (M_bound : ℝ) 1) < log (p j).val := by
    have hL : log (max (M_bound : ℝ) 1) ≤ L₀ := le_max_left _ _
    exact (hL.trans hper).trans_lt (hp j).2.2.1
  have hp_pos : (0 : ℝ) < (p j).val := by exact_mod_cast (p j).property.pos
  have hreal : (M_bound : ℝ) < (p j).val :=
    (le_max_left _ _).trans_lt ((log_lt_log_iff (by positivity) hp_pos).mp hlog_lt)
  exact_mod_cast hreal

end MetricChecks

end

end Erdos137.FinalClose

#print axioms Erdos137.FinalClose.frame_sequence_injective
#print axioms Erdos137.FinalClose.frame_graph_linearIndependent
#print axioms Erdos137.FinalClose.frame_graph_linearIndependent_eventually
#print axioms Erdos137.FinalClose.frame_pure_beta
#print axioms Erdos137.FinalClose.frame_pure_beta_eventually
#print axioms Erdos137.FinalClose.frame_row_cost
#print axioms Erdos137.FinalClose.frame_rows_psd
#print axioms Erdos137.FinalClose.packet_b_nonneg
#print axioms Erdos137.FinalClose.choose_pace_discount
#print axioms Erdos137.FinalClose.closed_superset_with
#print axioms Erdos137.FinalClose.height_grid_ready
