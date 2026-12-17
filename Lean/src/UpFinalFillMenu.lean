import UpFinalPlanPi
import UpChebEdgeForward
import UpChebEdgeRear
import UpChebSweepCore
import UpChebSweepMarked
import UpChebEdgeMarked
import UpChebTrialCandidate

/-!
# Common-Filler Menu (`markedFill`) & Obstruction 2 Shifted-`r` Sweep Wrappers

This module implements:
1. The extended `markedFill` calibration menu adding common filler slots `.inr (p, idx)` with
   constant ask `1` across all `Fin r₄` coordinates, proving `markedFill_offset_eq`,
   `markedFill_slope_eq`, `markedFill_credit_eq`, and `markedFill_scale_eq`.
2. Exact filler cancellation (`Λ_fill p`) in both the forward extension
   (`markedFill_bill`, `forward_extension_fill`, `Split.forward_marked_fill`) and the
   rear extension (`dual_bill_fill`, `rear_extension_fill`, `Split.rear_marked_fill`), via
   `pivotSum_const_one`, `gamma_smul`, and `rowRate_smul`.
3. Obstruction 2 shifted-`r` sweep wrappers (`overhead K + Δ₀`):
   - `RawPacketShift`, `sweep_bounds_shift`, `globalPackets_select_shift`,
   - `half_core_fill_shift` (at `a₀ = (x.basal p s).history` with `r' = shiftR C_fill.r Δ₀` and
     `U := Finset.univ.image (fun z : σ => Sum.inl (p, z))`, overhead `step * r₂ * (overhead E + Δ₀)`),
   - `split_swept_fill_shift`, `polar_select_fill_shift`, and `polar_select_global_fill_shift`.
-/

namespace Erdos137.Calibration.Edge

open NumberField Finset Matrix Real
open Erdos137.Up Erdos137.Price Erdos137.Price.D5
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Erdos137.Scalar.Frame
open Erdos137.Scalar.Frame.Polar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone WindowPrice Profile
open Erdos137.FinalPlan

open scoped Classical BigOperators

noncomputable section

/-! ## Section 1: `pivotSum` and Scaling Helpers -/

section PivotAndScaling

open Submodule Module Clear Reverse

/-- For any invertible matrix `M`, the constant selector `fun _ => 1` contributes pivot `1`
at every row once `1 ≤ N`. -/
theorem pivotSum_const_one {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (𝓞 K)) (hM : IsUnit M)
    {N : ℕ} (hN : 1 ≤ N) (j : Fin n) :
    pivotSum (fun i => M i) (selectors K (fun _ => 1)) N j = 1 := by
  obtain ⟨T, hT⟩ := chart M hM (Equiv.refl (Fin n))
  let S := selectors K (fun _ : Fin n => 1)
  have hS1 : fieldSpan (S 1) = ⊤ := by
    rw [eq_top_iff']
    intro x
    have hx : x = ∑ l : Fin n, x l • (Pi.single l (1 : K) : Fin n → K) := by
      ext m
      rw [Finset.sum_apply, Finset.sum_eq_single m]
      · simp
      · intro l _ hl
        simp [Pi.single_eq_of_ne hl.symm]
      · simp
    rw [hx]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (subset_span ?_)
    refine ⟨Pi.single l (1 : 𝓞 K), ⟨⟨l, le_rfl⟩, rfl⟩, ?_⟩
    ext m
    by_cases hm : m = l <;> simp [liftRows, hm]
  have hS_ge2 : ∀ k ≥ 2, fieldSpan (S k) = ⊥ := by
    intro k hk
    have hEmpty : S k = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨l, hl⟩, _⟩
      change k ≤ 1 at hl
      omega
    simp [fieldSpan, hEmpty]
  unfold pivotSum
  rw [Finset.sum_eq_single 0]
  · change (finrank K ↥(fieldSpan (S 1) ⊓ fieldSpan (initial (fun i => M i) (j.val + 1))) : ℝ) -
      (finrank K ↥(fieldSpan (S 1) ⊓ fieldSpan (initial (fun i => M i) j.val)) : ℝ) = 1
    have hcoeff1 : Polar.coefficient T (S 1) = ⊤ := by
      rw [Polar.coefficient, hS1]
      exact Submodule.comap_top _
    have hstep := head_step (⊤ : Submodule K (Fin n → K)) j
    have hpiv : pivot (⊤ : Submodule K (Fin n → K)) j :=
      ⟨Pi.single j 1, trivial, Pi.single_eq_same .., fun l hl =>
        Pi.single_eq_of_ne (Fin.ne_of_gt hl) _⟩
    simp only [hpiv, ↓reduceIte, top_inf_eq] at hstep
    have hd1 := ordered_dim T (fun i => M i) hT (S 1) (j.val + 1)
    have hd0 := ordered_dim T (fun i => M i) hT (S 1) j.val
    rw [hcoeff1, top_inf_eq] at hd1 hd0
    change dim (headSpace K n (j.val + 1)) = _ at hd1
    change dim (headSpace K n j.val) = _ at hd0
    linarith [hstep, hd1, hd0]
  · intro k hk hne
    have hk2 : k + 1 ≥ 2 := by omega
    have hbot : ∀ W : Submodule K (Fin n → K),
        finrank K ↥(fieldSpan (S (k + 1)) ⊓ W) = 0 := fun W => by
      rw [hS_ge2 (k + 1) hk2, bot_inf_eq, finrank_bot]
    rw [hbot, hbot, Nat.cast_zero, sub_self]
  · intro h0
    exact (h0 (Finset.mem_range.mpr hN)).elim

/-- Raising the threshold `N` past `max_l (q l)` does not change `pivotSum M (selectors K q) N`. -/
theorem pivotSum_eq_of_le {K I : Type} [Field K] [NumberField K] [DecidableEq I] {n : ℕ}
    (R : Fin n → I → 𝓞 K) (q : I → ℕ) {N₀ N₁ : ℕ}
    (hq : ∀ l, q l ≤ N₀) (hN : N₀ ≤ N₁) (j : Fin n) :
    pivotSum R (selectors K q) N₁ j = pivotSum R (selectors K q) N₀ j := by
  unfold pivotSum
  symm
  refine Finset.sum_subset (Finset.range_mono hN) ?_
  intro k hk1 hk0
  rw [Finset.mem_range] at hk1 hk0
  have hk_gt : N₀ < k + 1 := by omega
  have hEmpty : selectors K q (k + 1) = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨l, hl⟩, _⟩
    exact Nat.not_lt_of_le (hq l) (lt_of_lt_of_le hk_gt hl)
  have hbot : ∀ W : Submodule K (I → K),
      finrank K ↥(fieldSpan (selectors K q (k + 1)) ⊓ W) = 0 := fun W => by
    have hs : fieldSpan (selectors K q (k + 1)) = ⊥ := by
      rw [eq_bot_iff, fieldSpan, Submodule.span_le]
      rintro x ⟨y, hy, rfl⟩
      rw [hEmpty] at hy
      exact False.elim ((Set.mem_empty_iff_false y).mp hy)
    rw [hs, bot_inf_eq, finrank_bot]
  rw [hbot, hbot, Nat.cast_zero, sub_self]

/-- Scaling an invertible complex matrix by a positive real scalar scales every `lengthRow` by `c`. -/
theorem lengthRow_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hm : M.det ≠ 0)
    {c : ℝ} (hc : 0 < c) (i : Fin n) :
    lengthRow ((c : ℂ) • M) i = c * lengthRow M i := by
  obtain ⟨A, U, ν, hl, hd, hp, he, hu, _⟩ := triangular_basis M hm
  have hcν : ∀ a, 0 < c * ν a := fun a => mul_pos hc (hp a)
  have he' : ∀ a j, (A * ((c : ℂ) • M)) a j = ((c * ν a : ℝ) : ℂ) * U a j := by
    intro a j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, he a j, Complex.ofReal_mul]
    ring
  have h1 : lengthRow M = ν :=
    row_of_factor M hp (front_volume A M U ν hl hd hp he hu)
  have h2 : lengthRow ((c : ℂ) • M) = fun a => c * ν a :=
    row_of_factor ((c : ℂ) • M) hcν (front_volume A ((c : ℂ) • M) U (fun a => c * ν a) hl hd hcν he' hu)
  rw [h1, h2]

theorem stdFrame_smul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (𝓞 K)) (τ : K →+* ℂ) (S : Fin n → ℝ) (c : ℝ) :
    stdFrame M τ (fun j => c * S j) = (c : ℂ) • stdFrame M τ S := by
  ext i j
  simp only [stdFrame, squareRows, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  ring

theorem gamma_smul {K P : Type} [Field K] [NumberField K] {m : P → ℕ}
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (hM : ∀ i, IsUnit (M i))
    (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (hS : ∀ τ i j, 0 < S τ i j)
    (c : P → ℝ) (hc : ∀ i, 0 < c i) (τ : K →+* ℂ) (q : P) (j : Fin (m q)) :
    gamma M (fun τ' q' l => c q' * S τ' q' l) τ q j = Real.log (c q) + gamma M S τ q j := by
  have hMq : (M q).det ≠ 0 := ((hM q).map Matrix.detMonoidHom).ne_zero
  obtain ⟨U, ν, _, _, hp, _, hv⟩ := local_gs M S hM hS τ q
  have hcν : ∀ a, 0 < c q * ν a := fun a => mul_pos (hc q) (hp a)
  let M_ℂ := squareRows (M q) (Equiv.refl _) τ (S τ q)
  have hne : M_ℂ.det ≠ 0 := square_ne (M q) (Equiv.refl _) τ (S τ q) (hS τ q) hMq
  obtain ⟨A, Q, ν', hl', hd', hp', he', hq', _⟩ := triangular_basis M_ℂ hne
  have hν_eq : ν' = ν := by
    have hL1 := row_of_factor M_ℂ hp' (front_volume A M_ℂ Q ν' hl' hd' hp' he' hq')
    have hL2 := row_of_factor M_ℂ hp hv
    exact hL1.symm.trans hL2
  have he_smul : ∀ a l, (A * ((c q : ℂ) • M_ℂ)) a l = ((c q * ν' a : ℝ) : ℂ) * Q a l := by
    intro a l
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, he' a l, Complex.ofReal_mul]
    ring
  have hsmul_mat : squareRows (M q) (Equiv.refl _) τ (fun l => c q * S τ q l) = (c q : ℂ) • M_ℂ := by
    ext a l
    simp only [M_ℂ, squareRows, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hfc : ∀ l, fronts M (fun τ' q' a => c q' * S τ' q' a) τ q l =
      ∑ a : Before (m q) l, Real.log (c q * ν' a.val) := by
    intro l
    rw [fronts, hsmul_mat]
    exact front_volume A ((c q : ℂ) • M_ℂ) Q (fun a => c q * ν' a) hl' hd'
      (fun a => mul_pos (hc q) (hp' a)) he_smul hq' l
  have hlen1 := length_eq M S ν hp hv
  have hlen2 := length_eq M (fun τ' q' a => c q' * S τ' q' a) (fun a => c q * ν' a)
    (fun a => mul_pos (hc q) (hp' a)) hfc
  have hrat1 := congrFun hlen1 j
  have hrat2 := congrFun hlen2 j
  simp only [lengthAt, hν_eq] at hrat1 hrat2
  have hlog : Real.exp (gamma M (fun τ' q' a => c q' * S τ' q' a) τ q j) =
      Real.exp (Real.log (c q) + gamma M S τ q j) := by
    rw [hrat2, Real.exp_add, Real.exp_log (hc q), hrat1]
  exact Real.exp_injective hlog

theorem rowRate_smul {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (𝓞 K)) (hM : IsUnit M)
    (S : (K →+* ℂ) → Fin n → ℝ) (hS : ∀ τ j, 0 < S τ j)
    {c : ℝ} (hc : 0 < c) (B : ℝ) (j : Fin n) :
    rowRate M (fun τ l => c * S τ l) B j = Module.finrank ℚ K * Real.log c + rowRate M S B j := by
  unfold rowRate
  have hcard : Fintype.card (K →+* ℂ) = Module.finrank ℚ K := Embeddings.card K ℂ
  have hsum : (∑ τ : K →+* ℂ,
      gamma (m := fun _ : Unit => n) (fun _ => M) (fun τ' _ l => c * S τ' l) τ () j) =
      (∑ τ : K →+* ℂ, (Real.log c +
        gamma (m := fun _ : Unit => n) (fun _ => M) (fun τ' _ l => S τ' l) τ () j)) := by
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact gamma_smul (m := fun _ : Unit => n) (fun _ => M) (fun _ => hM)
      (fun τ' _ l => S τ' l) (fun τ' _ l => hS τ' l) (fun _ => c) (fun _ => hc) τ () j
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  ring

end PivotAndScaling

/-! ## Section 2: Common-Filler Menu `markedFill` -/

section MarkedFill

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))

set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card (I₀ ⊕ C₀)
local notation "r₂" => (rk + rk)
local notation "r₄" => (r₂ + r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N := C₀) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)

abbrev β_fill (G : ℕ) (σ : Type) (f₁ : ℕ) := (Fin G × σ) ⊕ (Fin G × Fin f₁)
abbrev α_fill (E : Type) [Field E] [NumberField E] {t : ℝ} (m : Mesh t) :=
  (Gal(E/ℚ) × ↥m.s) ⊕ PUnit.{1}

/-- Sum of filler band lengths at coordinate `p : Fin G`. -/
def fillerLen {G f₁ : ℕ} (band_fill : Fin G × Fin f₁ → Band) (p : Fin G) : ℝ :=
  ∑ idx : Fin f₁, (band_fill (p, idx)).len

theorem fillerLen_nonneg {G f₁ : ℕ} (band_fill : Fin G × Fin f₁ → Band) (p : Fin G) :
    0 ≤ fillerLen band_fill p :=
  Finset.sum_nonneg fun idx _ => (band_fill (p, idx)).len_pos.le

/-- Extended calibration menu `markedFill`: keeps all `.inl (p, z)` slots from `marked A e D₀ J₀ r hr`
and adds one filler cluster `.inr (p, idx)` per `(p, idx)` with a single slot asking `1` on every coordinate. -/
def markedFill (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
    (shift_fill : Fin G × Fin f₁ → ℕ)
    (band_fill : Fin G × Fin f₁ → Band)
    (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
    (hbound : ∀ x, band_fill x ≤ J₀.cover)
    (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
      Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
        ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
    (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ) :
    Menu E (α_fill E A.m) (β_fill G σ f₁) σ G r₄ where
  R := {
    U := (J₀.U.image Sum.inl) ∪ (Finset.univ.image Sum.inr)
    cluster := Sum.elim J₀.band band_fill
    envelope := J₀.cover
    bound := by
      rintro (u | v) hk
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hk
        rcases hk with ⟨u', hu', h⟩ | ⟨v', _, h⟩
        · obtain rfl := Sum.inl.inj h
          exact J₀.bound u' hu'
        · cases h
      · exact hbound v
    sep := by
      intro k _ l _ hne
      exact hsep (Set.mem_univ k) (Set.mem_univ l) hne
    slots := Sum.elim (fun _ => Finset.univ.image Sum.inl) (fun _ => {Sum.inr PUnit.unit})
    pos := Sum.elim Prod.fst Prod.fst
    D := fun k a => match k, a with
      | .inl u, .inl a' => (A.m.band a'.2).scale (J₀.band u).lo (J₀.band u).pos
      | .inr v, _ => band_fill v
      | .inl u, .inr _ => J₀.band u
    inside := by
      rintro (u | v) hk (a' | ⟨⟩) ha
      · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hk
        have hu : u ∈ J₀.U := by
          rcases hk with ⟨u', hu', h⟩ | ⟨_, _, h⟩
          · exact Sum.inl.inj h ▸ hu'
          · cases h
        exact cell_inside A.m (J₀.band u) (J₀.wide u hu) a'.2
      · simp at ha
      · exact le_rfl
      · exact le_rfl
    τ := fun k a => match k, a with
      | .inl _, .inl a' => a'.1⁻¹
      | .inr v, _ => τ_fill v
      | .inl _, .inr _ => 1
    apart := by
      rintro (u | v) hk a₁ ha₁ a₂ ha₂ hne he
      · rcases a₁ with a₁ | ⟨⟩
        · rcases a₂ with a₂ | ⟨⟩
          · refine cell_apart A.m (J₀.band u) fun h2 => hne ?_
            exact congrArg Sum.inl (Prod.ext (inv_injective he) h2)
          · rcases Finset.mem_image.mp ha₂ with ⟨_, _, h⟩
            cases h
        · rcases Finset.mem_image.mp ha₁ with ⟨_, _, h⟩
          cases h
      · have h₁ : a₁ = Sum.inr PUnit.unit := by
          have : a₁ ∈ ({Sum.inr PUnit.unit} : Finset (α_fill E A.m)) := ha₁
          exact Finset.mem_singleton.mp this
        have h₂ : a₂ = Sum.inr PUnit.unit := by
          have : a₂ ∈ ({Sum.inr PUnit.unit} : Finset (α_fill E A.m)) := ha₂
          exact Finset.mem_singleton.mp this
        exact (hne (h₁.trans h₂.symm)).elim
    shift := Sum.elim J₀.shift shift_fill
    q := fun _ _ _ => 0
  }
  N := max N₀ 1
  ask := fun k z a j => match k, a with
    | .inl u, .inl a' => if u.2 = z then asks A e a' j else 0
    | .inl _, .inr _ => 0
    | .inr _, _ => 1
  cap := by
    rintro (u | v) _ s (a' | ⟨⟩) ha j
    · dsimp only
      split_ifs
      · exact (asks_le A e a' j).trans (le_max_left _ _)
      · exact Nat.zero_le _
    · simp at ha
    · simp only
      exact le_max_right _ _
    · simp only
      exact le_max_right _ _
  weight := fun _ _ => discount rk D₀
  r := r
  pos := hr

section FillProps

variable (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
  (shift_fill : Fin G × Fin f₁ → ℕ)
  (band_fill : Fin G × Fin f₁ → Band)
  (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
  (hbound : ∀ x, band_fill x ≤ J₀.cover)
  (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
    Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
      ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "Cf" => markedFill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

theorem markedFill_baseRate_eq (p : Fin G) :
    (Cf).baseRate p = (C).baseRate p := rfl

theorem markedFill_slope_eq (k : ℕ) :
    (Cf).slope k = (C).slope k := rfl

theorem markedFill_offset_eq (p : Fin G) (k : ℕ) :
    (Cf).offset p k = (C).offset p k := rfl

theorem markedFill_blank_weight (p : Fin G) (j : Fin r₂) (τ : E →+* ℂ) :
    (Cf).weight τ p (Fin.natAdd r₂ j) = 0 :=
  marked_blank A e D₀ J₀ r hr p j τ

theorem markedFill_credit_eq (d : History G σ) (p : Fin G) (j : Fin r₄) :
    (Cf).credit d p j =
      (if (d p).isSome then fillerLen band_fill p else 0) + (C).credit d p j := by
  unfold Menu.credit
  change (∑ u ∈ (J₀.U.image Sum.inl) ∪ (Finset.univ.image Sum.inr), _) = _
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy => by
    rw [Finset.mem_image] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, h⟩
    cases h)]
  have h1 : (∑ u ∈ J₀.U.image Sum.inl,
      if (Cf).R.pos u = p then
        ∑ a ∈ (Cf).R.slots u, ↑(((Cf).ledger d).q u a j) * ((Cf).R.D u a).len
      else 0) =
      ∑ u ∈ J₀.U, if (C).R.pos u = p then
        ∑ a ∈ (C).R.slots u, ↑(((C).ledger d).q u a j) * ((C).R.D u a).len else 0 := by
    rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hpos : (Cf).R.pos (.inl u) = (C).R.pos u := rfl
    rw [hpos]
    split_ifs
    · change (∑ a ∈ Finset.univ.image Sum.inl, _) = ∑ a ∈ Finset.univ, _
      rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Menu.ledger, markedFill, marked, Grid.menu, meshLedger, Sum.elim]
      cases d u.1 with
      | none => rfl
      | some z =>
        simp only [Option.elim_some]
        split_ifs <;> rfl
    · rfl
  have h2 : (∑ u ∈ Finset.univ.image Sum.inr,
      if (Cf).R.pos u = p then
        ∑ a ∈ (Cf).R.slots u, ↑(((Cf).ledger d).q u a j) * ((Cf).R.D u a).len
      else 0) =
      if (d p).isSome then fillerLen band_fill p else 0 := by
    rw [Finset.sum_image (fun x _ y _ h => Sum.inr.inj h)]
    have hpt : ∀ v : Fin G × Fin f₁,
        (if (Cf).R.pos (.inr v) = p then
          ∑ a ∈ (Cf).R.slots (.inr v), ↑(((Cf).ledger d).q (.inr v) a j) * ((Cf).R.D (.inr v) a).len
         else 0) =
        if v.1 = p then ((d p).elim 0 (fun _ => (1 : ℕ)) : ℝ) * (band_fill v).len else 0 := by
      intro v
      change (if v.1 = p then ∑ a ∈ ({Sum.inr PUnit.unit} : Finset _), _ else 0) = _
      split_ifs with hp
      · rw [Finset.sum_singleton]
        dsimp only [Menu.ledger, markedFill, Sum.elim]
        rw [hp]
        cases d p <;> norm_num
      · rfl
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    have hG : ∀ q : Fin G,
        (∑ idx : Fin f₁, if q = p then ((d p).elim 0 (fun _ => (1 : ℕ)) : ℝ) * (band_fill (q, idx)).len else 0) =
        if q = p then ∑ idx : Fin f₁, ((d p).elim 0 (fun _ => (1 : ℕ)) : ℝ) * (band_fill (p, idx)).len else 0 := by
      intro q
      split_ifs with hq
      · subst hq; rfl
      · simp
    dsimp only
    simp_rw [hG]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    cases d p with
    | none => simp
    | some _ => simp [fillerLen]
  rw [h1, h2]
  exact add_comm _ _

theorem markedFill_credit_update (h : History G σ) (p : Fin G) (s : σ) (j : Fin r₄) :
    (Cf).credit (Function.update h p (some s)) p j =
      fillerLen band_fill p + (C).credit (Function.update h p (some s)) p j := by
  have h1 := markedFill_credit_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    (Function.update h p (some s)) p j
  simpa using h1

theorem markedFill_scale_eq {d : History G σ} {p : Fin G} (hp : (d p).isSome)
    (τ : E →+* ℂ) (j : Fin r₄) :
    (Cf).scale d τ p j =
      Real.exp (fillerLen band_fill p / Module.finrank ℚ E) * (C).scale d τ p j := by
  unfold Menu.scale
  rw [markedFill_credit_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr d p j]
  simp only [hp, ↓reduceIte, add_div, add_comm (fillerLen band_fill p / _),
    ← add_assoc, Real.exp_add, mul_comm]
  rfl

theorem markedFill_scale_update (h : History G σ) (p : Fin G) (s : σ) (τ : E →+* ℂ) :
    (Cf).scale (Function.update h p (some s)) τ p =
      fun j => Real.exp (fillerLen band_fill p / Module.finrank ℚ E) * doubled (sz τ) j := by
  funext j
  have h1 := markedFill_scale_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    (d := Function.update h p (some s)) (p := p) (by simp) τ j
  have h2 := congrFun (marked_scale A e D₀ J₀ r hr h p s τ) j
  rw [h1, h2]

end FillProps

/-! ## Section 3: Exact Filler Cancellation in Forward and Rear Extensions -/

section Cancellation

variable (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
  (shift_fill : Fin G × Fin f₁ → ℕ)
  (band_fill : Fin G × Fin f₁ → Band)
  (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
  (hbound : ∀ x, band_fill x ≤ J₀.cover)
  (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
    Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
      ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "Cf" => markedFill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

/-- Exact splitting of `localJet` under `markedFill` at any history `d₁` with `d₁ p = some s`:
the `.inl` marked slots contribute the unpadded `localJet` of `marked` (even with `N = max N₀ 1`),
while `.inr` filler slots contribute the constant `fillerLen band_fill p`. -/
theorem localJet_markedFill_eq {p : Fin G} (Y : Fin G → Factor E r₄) (hu : IsUnit (Y p))
    (d₁ : History G σ) {s : σ} (hp : d₁ p = some s) (j : Fin r₄) :
    localJet Y ((Cf).ledger d₁) (Cf).N p j =
      localJet Y ((C).ledger d₁) (C).N p j + fillerLen band_fill p := by
  unfold localJet
  change (∑ u ∈ (J₀.U.image Sum.inl) ∪ (Finset.univ.image Sum.inr), _) = _
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun x hx hy => by
    rw [Finset.mem_image] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, h⟩
    cases h)]
  have h1 : (∑ u ∈ J₀.U.image Sum.inl,
      if h : ((Cf).ledger d₁).pos u = p then
        ∑ a ∈ ((Cf).ledger d₁).slots u,
          pivotSum (Y (((Cf).ledger d₁).pos u))
            (selectors E (((Cf).ledger d₁).q u a)) (Cf).N
            (Fin.cast (congrArg (fun _ => r₄) h.symm) j) *
          (((Cf).ledger d₁).D u a).len
      else 0) =
      ∑ u ∈ J₀.U,
      if h : ((C).ledger d₁).pos u = p then
        ∑ a ∈ ((C).ledger d₁).slots u,
          pivotSum (Y (((C).ledger d₁).pos u))
            (selectors E (((C).ledger d₁).q u a)) (C).N
            (Fin.cast (congrArg (fun _ => r₄) h.symm) j) *
          (((C).ledger d₁).D u a).len
      else 0 := by
    rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hpu : u.1 = p
    · have hpu1 : ((Cf).ledger d₁).pos (.inl u) = p := hpu
      have hpu2 : ((C).ledger d₁).pos u = p := hpu
      rw [dite_eq_left hpu1, dite_eq_left hpu2]
      change (∑ a ∈ Finset.univ.image Sum.inl, _) = ∑ a ∈ Finset.univ, _
      rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj h)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hlen : (((Cf).ledger d₁).D (.inl u) (.inl a)).len = (((C).ledger d₁).D u a).len := rfl
      have hq : ∀ l, ((C).ledger d₁).q u a l ≤ N₀ := by
        intro l
        dsimp only [Menu.ledger, marked, Grid.menu, meshLedger]
        cases d₁ u.1 with
        | none => exact Nat.zero_le _
        | some z =>
          simp only [Option.elim_some]
          split_ifs
          · exact asks_le A e a l
          · exact Nat.zero_le _
      have hpiv := pivotSum_eq_of_le (Y u.1) (((C).ledger d₁).q u a) hq (le_max_left N₀ 1) j
      have hqeq : ((Cf).ledger d₁).q (.inl u) (.inl a) = ((C).ledger d₁).q u a := by
        funext l
        dsimp only [Menu.ledger, markedFill, marked, Grid.menu, meshLedger, Sum.elim]
        cases d₁ u.1 with
        | none => rfl
        | some z =>
          simp only [Option.elim_some]
          split_ifs <;> rfl
      rw [hqeq, hlen]
      have hpos1 : Y (((Cf).ledger d₁).pos (.inl u)) = Y u.1 := by rw [hpu1, hpu]
      have hpos2 : Y (((C).ledger d₁).pos u) = Y u.1 := by rw [hpu2, hpu]
      rw [hpos1, hpos2]
      exact congrArg (· * (((C).ledger d₁).D u a).len) hpiv
    · have hpu1 : ((Cf).ledger d₁).pos (.inl u) ≠ p := hpu
      have hpu2 : ((C).ledger d₁).pos u ≠ p := hpu
      rw [dite_eq_right hpu1, dite_eq_right hpu2]
  have h2 : (∑ u ∈ Finset.univ.image Sum.inr,
      if h : ((Cf).ledger d₁).pos u = p then
        ∑ a ∈ ((Cf).ledger d₁).slots u,
          pivotSum (Y (((Cf).ledger d₁).pos u))
            (selectors E (((Cf).ledger d₁).q u a)) (Cf).N
            (Fin.cast (congrArg (fun _ => r₄) h.symm) j) *
          (((Cf).ledger d₁).D u a).len
      else 0) = fillerLen band_fill p := by
    rw [Finset.sum_image (fun x _ y _ h => Sum.inr.inj h)]
    have hpt : ∀ v : Fin G × Fin f₁,
        (if h : ((Cf).ledger d₁).pos (.inr v) = p then
          ∑ a ∈ ((Cf).ledger d₁).slots (.inr v),
            pivotSum (Y (((Cf).ledger d₁).pos (.inr v)))
              (selectors E (((Cf).ledger d₁).q (.inr v) a)) (Cf).N
              (Fin.cast (congrArg (fun _ => r₄) h.symm) j) *
            (((Cf).ledger d₁).D (.inr v) a).len
         else 0) =
        if v.1 = p then (band_fill v).len else 0 := by
      intro v
      by_cases hpv : v.1 = p
      · have hpv' : ((Cf).ledger d₁).pos (.inr v) = p := hpv
        rw [dite_eq_left hpv']
        simp only [hpv, ↓reduceIte]
        change ∑ a ∈ ({Sum.inr PUnit.unit} : Finset _), _ = _
        rw [Finset.sum_singleton]
        have hq1 : ((Cf).ledger d₁).q (.inr v) (.inr PUnit.unit) = fun _ => 1 := by
          funext l
          dsimp only [Menu.ledger, markedFill, Sum.elim]
          rw [hpv, hp]
          rfl
        have huv : IsUnit (Y (((Cf).ledger d₁).pos (.inr v))) := by
          change IsUnit (Y v.1)
          rw [hpv]
          exact hu
        have hcastv : Fin.cast (congrArg (fun _ => r₄) hpv'.symm) j = j := by ext; rfl
        have hpiv1 : pivotSum (Y (((Cf).ledger d₁).pos (.inr v))) (selectors E (fun _ => 1))
            (Cf).N j = 1 :=
          pivotSum_const_one _ huv (le_max_right N₀ 1) j
        rw [hq1, hcastv, hpiv1, one_mul]
        rfl
      · have hpv' : ((Cf).ledger d₁).pos (.inr v) ≠ p := hpv
        rw [dite_eq_right hpv']
        simp only [hpv, ↓reduceIte]
    simp_rw [hpt]
    rw [Fintype.sum_prod_type]
    have hG : ∀ q : Fin G,
        (∑ idx : Fin f₁, if q = p then (band_fill (q, idx)).len else 0) =
        if q = p then ∑ idx : Fin f₁, (band_fill (p, idx)).len else 0 := by
      intro q
      split_ifs with hq
      · subst hq; rfl
      · simp
    dsimp only
    simp_rw [hG]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [h1, h2]
  rfl

theorem localJet_markedFill_ge {p : Fin G} (Y : Fin G → Factor E r₄) (hu : IsUnit (Y p))
    (d₁ : History G σ) {s : σ} (hp : d₁ p = some s) (j : Fin r₄) :
    fillerLen band_fill p ≤ localJet Y ((Cf).ledger d₁) (Cf).N p j := by
  rw [localJet_markedFill_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr Y hu d₁ hp j]
  exact le_add_of_nonneg_left (localJet_nonneg Y ((C).ledger d₁) (C).N p j)

theorem markedFill_bill [NeZero r₄] (p : Fin G) (s : σ)
    (L : Factor E r₂) (h : Fin r₂ → ℝ) (d : History G σ)
    (Y : Fin G → Factor E r₄) (hY : Y p = couple false L) (hu : ∀ i, IsUnit (Y i)) (k : ℕ) :
    have d' := Function.update d p (some s);
    mainBill (padHeight h)
      (fun j => offsetPrice Y ((Cf).ledger d') (Cf).N (Cf).r ((Cf).scale d') p k +
        ∑ τ, gamma Y ((Cf).scale d') τ p j)
      (localJet Y ((Cf).ledger d') (Cf).N p) =
    mainBill h (rowRate L sz ((Cf).offset p k)) (physicalJet A.m q₀ N₀ e L) := by
  intro d'
  have hBase := marked_bill A e D₀ J₀ r hr p s L h d Y hY hu k
  have hd'_eq : d' p = some s := by simp [d']
  have hOff_fill : offsetPrice Y ((Cf).ledger d') (Cf).N (Cf).r ((Cf).scale d') p k =
      (C).offset p k := by
    rw [Menu.offset_eq (Cf) d' Y k hu p, markedFill_offset_eq]
  have hOff_C : offsetPrice Y ((C).ledger d') (C).N (C).r ((C).scale d') p k =
      (C).offset p k :=
    Menu.offset_eq C d' Y k hu p
  have hGamma : ∀ j : Fin r₄,
      (∑ τ : E →+* ℂ, gamma Y ((Cf).scale d') τ p j) =
      fillerLen band_fill p + ∑ τ : E →+* ℂ, gamma Y ((C).scale d') τ p j := by
    intro j
    let c : Fin G → ℝ := fun q =>
      if q = p then Real.exp (fillerLen band_fill p / Module.finrank ℚ E) else 1
    have hc : ∀ q, 0 < c q := fun q => by
      dsimp only [c]; split_ifs <;> positivity
    have hS : ∀ τ q l, 0 < (C).scale d' τ q l := (C).scale_pos d'
    have hscale_eq : ∀ τ l, (Cf).scale d' τ p l = c p * (C).scale d' τ p l := by
      intro τ l
      simp only [c, ↓reduceIte]
      exact markedFill_scale_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
        (by simp [d']) τ l
    have hgam : ∀ τ : E →+* ℂ,
        gamma Y ((Cf).scale d') τ p j =
        Real.log (c p) + gamma Y ((C).scale d') τ p j := by
      intro τ
      have hSc : ∀ τ' l, (Cf).scale d' τ' p l = c p * (C).scale d' τ' p l := hscale_eq
      have heq_f : gamma Y ((Cf).scale d') τ p j =
          gamma Y (fun τ' q' l => c q' * (C).scale d' τ' q' l) τ p j := by
        unfold gamma fronts
        have hsq : squareRows (Y p) (Equiv.refl _) τ ((Cf).scale d' τ p) =
            squareRows (Y p) (Equiv.refl _) τ (fun l => c p * (C).scale d' τ p l) := by
          ext a b
          simp [squareRows, hSc τ b]
        rw [hsq]
      rw [heq_f, gamma_smul Y hu ((C).scale d') hS c hc τ p j]
    simp_rw [hgam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Embeddings.card, nsmul_eq_mul]
    simp only [c, ↓reduceIte, Real.log_exp]
    have hfin : (Module.finrank ℚ E : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    rw [mul_div_cancel₀ _ hfin]
  have hMain :
      mainBill (padHeight h)
        (fun j => offsetPrice Y ((Cf).ledger d') (Cf).N (Cf).r ((Cf).scale d') p k +
          ∑ τ, gamma Y ((Cf).scale d') τ p j)
        (localJet Y ((Cf).ledger d') (Cf).N p) =
      mainBill (padHeight h)
        (fun j => offsetPrice Y ((C).ledger d') (C).N (C).r ((C).scale d') p k +
          ∑ τ, gamma Y ((C).scale d') τ p j)
        (localJet Y ((C).ledger d') (C).N p) := by
    unfold mainBill
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [hOff_fill, hOff_C, hGamma j,
      localJet_markedFill_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr Y (hu p) d' hd'_eq j]
    ring
  rw [hMain]
  exact hBase

theorem forward_extension_fill [NeZero r₄] (p : Fin G) (s : σ)
    (L : Factor E r₂) (h : Fin r₂ → ℝ)
    {Λ : Type} [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H : ℝ}
    (P : History G σ → Packets E Λ G r₄ b) (W : WindowPrice.System E)
    (k : Λ → ℕ) (x : State E σ G r₄) (D : ℝ) (u : Fin r₄)
    (hx : Valid B H p.val x) (ht : Legal B H L h)
    (hB : 1 ≤ B) (hH : 0 ≤ H) (hb : 0 < b) (hw : 0 < (P (x.basal p s).history).ω) :
    Extension (child B H) State.step ((Cf).rates k) (pay P W) D p.val x 0 (fun l =>
      Packets.laneValue W x p D (padHeight h) (P (x.basal p s).history) u
          (x.install p s (couple false L) (padHeight h)).mat l -
        Packets.laneValue W x p D 0 (P (x.basal p s).history) u x.mat l -
      mainBill h (rowRate L sz ((Cf).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) := by
  have hle := lane_extension P W Cf k x p s (couple false L) D (padHeight h) u
    hx (ht.pad hB hH) hb hw
  have hz := hx.install (s := s) (p := p) rfl (ht.pad hB hH)
  have hu : ∀ q, IsUnit ((x.install p s (couple false L) (padHeight h)).mat q) :=
    fun q => (hz.test q).unit
  have hm : (x.install p s (couple false L) (padHeight h)).mat p = couple false L := x.mat_eq ..
  have hcongr : ∀ l,
      mainBill (padHeight h)
        (fun j => offsetPrice (x.install p s (couple false L) (padHeight h)).mat
            ((Cf).ledger (x.basal p s).history) (Cf).N (Cf).r ((Cf).scale (x.basal p s).history) p (k l) +
          ∑ τ, gamma (x.install p s (couple false L) (padHeight h)).mat
            ((Cf).scale (x.basal p s).history) τ p j)
        (localJet (x.install p s (couple false L) (padHeight h)).mat
          ((Cf).ledger (x.basal p s).history) (Cf).N p) =
      mainBill h (rowRate L sz ((Cf).offset p (k l))) (physicalJet A.m q₀ N₀ e L) := by
    intro l
    exact markedFill_bill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
      p s L h x.history (x.install p s (couple false L) (padHeight h)).mat hm hu (k l)
  simp_rw [hcongr] at hle
  exact hle

theorem Split.forward_marked_fill [NeZero r₄] {p : Fin G} {s : σ}
    {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype Λ] [Nonempty Λ] [Profiles] {b : ℕ} {B H : ℝ}
    {A₁ : Env Y₁} {A₂ : Env Y₂} {u : Fin r₄}
    (F : Split E Λ A₁ A₂ b p u) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    (L Q : Factor E r₂) (h : Fin r₂ → ℝ)
    (hx : Valid B H p.val x) (hf : P (x.basal p s).history = F.packets)
    (ht : Legal B H L h) (hB : 1 ≤ B) (hH : 0 ≤ H) (hb : 0 < b) (hw : 0 < F.ω) :
    let R := F.program x D₁ L Q (evenDepth r₂ H)
    Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0 (fun l =>
      (W.C.cost (R.xTest (F.S l) h) - W.C.cost (R.leftBase (F.S l))) / F.scale -
        mainBill h (rowRate L sz ((Cf).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) := by
  have he := forward_extension_fill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    p s L h P W k x D₁ u hx ht hB hH hb (by rw [hf]; exact hw)
  rw [hf] at he
  simp_rw [F.lane_income x D₁ L Q (evenDepth r₂ H) h _ W s (hx.fresh p le_rfl).1] at he
  exact he

end Cancellation

/-! ### Exact Filler Cancellation in Dual / Rear Extension -/

section RearFill

theorem stdFrame_smul_all {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (𝓞 K)) (τ : K →+* ℂ)
    (S : Fin n → ℝ) (c : ℝ) :
    stdFrame M τ (fun j => c * S j) = (c : ℂ) • stdFrame M τ S := by
  ext i j
  simp only [stdFrame, squareRows, Matrix.mul_diagonal, Equiv.refl_apply, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_mul]
  ring

theorem mainBill_smul_cancel {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M R : Matrix (Fin n) (Fin n) (𝓞 K))
    (V : (K →+* ℂ) → Fin n → ℝ) (hV : ∀ τ i, 0 < V τ i)
    {c : ℝ} (hc : 0 < c) (B : ℝ) (h : Fin n → ℝ) (H : ℝ)
    (J : Fin (n + n) → ℝ) :
    mainBill (opposite h H)
        (rowRate (dual R M) (fun τ => doubled (V τ)) B)
        (fun j => J j - Module.finrank ℚ K * Real.log c) =
      mainBill (opposite h H)
        (rowRate (dual R M) (fun τ k => c * doubled (V τ) k) B) J := by
  have hrow : ∀ j : Fin (n + n),
      rowRate (dual R M) (fun τ k => c * doubled (V τ) k) B j =
        Module.finrank ℚ K * Real.log c +
          rowRate (dual R M) (fun τ => doubled (V τ)) B j := by
    intro j
    rw [rowRate_eq, rowRate_eq]
    have hdet : ∀ τ, (stdFrame (dual R M) τ (doubled (V τ))).det ≠ 0 := fun τ =>
      std_ne (dual R M) τ (doubled (V τ)) (dual_unit R M) (doubled_pos (V τ) (hV τ))
    have hsum : (∑ τ : K →+* ℂ,
        Real.log (lengthRow (stdFrame (dual R M) τ (fun k => c * doubled (V τ) k)) j)) =
        ∑ τ : K →+* ℂ, (Real.log c +
          Real.log (lengthRow (stdFrame (dual R M) τ (doubled (V τ))) j)) := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      have hlr : lengthRow (stdFrame (dual R M) τ (doubled (V τ))) j ≠ 0 := by
        unfold lengthRow
        exact (Real.exp_pos _).ne'
      rw [stdFrame_smul_all, lengthRow_smul _ (hdet τ) hc j, Real.log_mul hc.ne' hlr]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
      nsmul_eq_mul]
    ring
  unfold mainBill
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hrow j]
  ring

theorem dual_bill_fill {K : Type} [Field K] [NumberField K] {n : ℕ}
    (M R : Matrix (Fin n) (Fin n) (𝓞 K))
    (S : (K →+* ℂ) → Fin n → ℝ)
    {c : ℝ} (Q : Fin n → ℕ) (B : ℝ)
    (h : Fin n → ℝ) {H δ : ℝ} (hh : ∀ i, h i ∈ Set.Icc 0 H) (hd : 0 ≤ δ)
    (hγ : ∀ τ i, Real.log (lengthRow (stdFrame (dual R M) τ (doubled (S τ))) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame M τ (S τ)) i) + Real.log (Q i) + δ)
    (J : Fin (n + n) → ℝ)
    (hj : ∀ i : Fin n, Module.finrank ℚ K * Real.log c ≤ J (dualOrder n (.inl i))) :
    mainBill (opposite h H)
        (rowRate (dual R M) (fun τ => doubled (S τ)) B)
        (fun j => J j - Module.finrank ℚ K * Real.log c) ≤
      rearBill H h (rowRate M S B) (fun i => Module.finrank ℚ K * Real.log (Q i)) +
        n * (H * (Module.finrank ℚ K * δ)) := by
  unfold mainBill rearBill
  rw [← Equiv.sum_comp (dualOrder n), Fintype.sum_sum_type]
  simp only [opposite, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, zero_mul,
    Finset.sum_const_zero, add_zero]
  rw [show (n : ℝ) * (H * (Module.finrank ℚ K * δ)) =
      ∑ _ : Fin n, H * (Module.finrank ℚ K * δ) by simp, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := Finset.sum_le_sum (s := Finset.univ) fun τ _ => hγ τ i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul, nsmul_eq_mul] at h₁
  have hJ_nonneg : 0 ≤ J (dualOrder n (.inl i)) - Module.finrank ℚ K * Real.log c :=
    sub_nonneg.mpr (hj i)
  have hBound :
      rowRate (dual R M) (fun τ => doubled (S τ)) B (dualOrder n (.inl i)) -
        (J (dualOrder n (.inl i)) - Module.finrank ℚ K * Real.log c) ≤
      rowRate M S B i + Module.finrank ℚ K * Real.log (Q i) + Module.finrank ℚ K * δ := by
    rw [rowRate_eq (dual R M), rowRate_eq M]
    linarith only [h₁, hJ_nonneg]
  have hp := mul_le_mul_of_nonneg_left hBound (sub_nonneg.mpr (hh i).2)
  have hr := mul_nonneg (hh i).1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)) hd)
  linarith only [hp, hr]

theorem paired_loss_fill {K X Y : Type} [Field K] [NumberField K] [Fintype X] [Nonempty X]
    {A : Env X} [Fintype Y] [Nonempty Y] {B : Env Y} {n b : ℕ}
    {P : Type} [Fintype P] [DecidableEq P] (p : P) (t : Fin (n + n))
    (R : RowProgram K A B n (Fin b × OtherWords (m := fun _ : P => n + n) p t))
    (M M₀ : P → Matrix (Fin (n + n)) (Fin (n + n)) (𝓞 K))
    (c : Fin b → Cut) (D : ℝ) (step : P → Fin (n + n) → ℝ)
    (hc : R.c = fun a => c a.1)
    (hd : R.d = fun a => laneBase (m := fun _ : P => n + n) p t D step a.2)
    [IsGalois ℚ K] [Profiles] [NeZero n]
    {α β : Type} (L : Ledger K P α β (fun _ => n + n)) (N : ℕ)
    (r : (K →+* ℂ) → ℝ) (U : (K →+* ℂ) → P → Fin (n + n) → ℝ)
    (W : WindowPrice.System K)
    (hm : M p = dual R.Q R.M) (h₀ : M₀ p = 1)
    (hu : ∀ q, IsUnit (M₀ q)) (hu' : ∀ q, IsUnit (M q))
    (he : ∀ q, q ≠ p → M q = M₀ q) (hz : ∀ i, step p i = 0)
    (hr : ∀ τ, 0 < r τ) (hs : ∀ τ i a, 0 < U τ i a)
    (hq : ∀ u ∈ L.U, ∀ a ∈ L.slots u, ∀ l, L.q u a l ≤ N)
    (V : (K →+* ℂ) → Fin n → ℝ) (hV_pos : ∀ τ i, 0 < V τ i)
    {c_fill : ℝ} (hc_pos : 0 < c_fill)
    (hV : ∀ τ, U τ p = fun k => c_fill * doubled (V τ) k)
    (hJet : ∀ i : Fin n, Module.finrank ℚ K * Real.log c_fill ≤
      localJet (m := fun _ : P => n + n) M L N p (dualOrder n (.inl i)))
    (Q : Fin n → ℕ) {δ top : ℝ} (hδ : 0 ≤ δ)
    (hγ : ∀ τ i, Real.log (lengthRow (stdFrame (dual R.Q R.M) τ (doubled (V τ))) (dualOrder n (.inl i))) ≤
      Real.log (lengthRow (stdFrame R.M τ (V τ)) i) + Real.log (Q i) + δ)
    (hdp : ∀ i, DepthRange (R.d i) top R.r)
    (hbox : ∀ j : Fin n, R.r (j.val + 1) ∈ Set.Icc 0 (R.r 0))
    {ω : ℝ} (hb : 0 < b) (hw : 0 < ω)
    (F : Fin b → ((P → Fin (n + n)) → 𝓞 K) →ₗ[𝓞 K] (X × Y → 𝓞 K))
    (hF : ∀ u j, (A.prod B).Typed (c u).J (datum (m := fun _ : P => n + n) (F u) j))
    (hf : ∀ u g, primingForm (m := fun _ : P => n + n) p t M (F u) g = R.jointMap (u, g))
    (S : Test K A) (T : Test K B) (k : ℕ) (base : ℝ) :
    let d := priorDepth (m := fun _ : P => n + n) D step
    let h := opposite (fun l : Fin n => R.r (l.val + 1)) (R.r 0)
    let d' := fun w : P → Fin (n + n) => d w + h (w p)
    let scale := (b : ℝ) * ω * Fintype.card (OtherWords (m := fun _ : P => n + n) p t)
    let cost M' := measured (m := fun _ : P => n + n) M' c F hF (pairedTest S T) W ω base
    let rates M' := expected (m := fun _ : P => n + n) M' L N r U k
    let B₀ := offsetPrice (m := fun _ : P => n + n) M L N r U p k
    W.C.cost (R.reverse S T) / scale -
      (W.C.cost (R.leftBase S) / scale + W.C.cost (R.yTest T 0) / scale) -
      rearBill (R.r 0) (fun l : Fin n => R.r (l.val + 1)) (rowRate R.M V B₀)
        (fun i => Module.finrank ℚ K * Real.log (Q i)) ≤
    ((n + n : ℕ) : ℝ) * ((cost M d' - cost M₀ d) - (price (rates M) d' - price (rates M₀) d)) +
      n * (R.r 0 * (Module.finrank ℚ K * δ)) := by
  have hchange := RowProgram.paired_change p t R M M₀ c D step hc hd L N r U W
    hm h₀ hu hu' he hz hr hs hq hb hw F hF hf S T k base
  have ha : 0 < (b : ℝ) * ω * Fintype.card (OtherWords (m := fun _ : P => n + n) p t) := by
    have : Nonempty (OtherWords (m := fun _ : P => n + n) p t) := ⟨⟨fun _ => t, rfl⟩⟩
    positivity
  let J_clean : Fin (n + n) → ℝ := fun j =>
    localJet (m := fun _ : P => n + n) M L N p j - Module.finrank ℚ K * Real.log c_fill
  have hb' := dual_bill_fill R.M R.Q V Q
    (offsetPrice (m := fun _ : P => n + n) M L N r U p k)
    (fun l : Fin n => R.r (l.val + 1)) hbox hδ hγ
    (localJet (m := fun _ : P => n + n) M L N p) hJet
  have hJ_eq :
      mainBill (opposite (fun l : Fin n => R.r (l.val + 1)) (R.r 0))
          (rowRate (dual R.Q R.M) (fun τ => doubled (V τ))
            (offsetPrice (m := fun _ : P => n + n) M L N r U p k))
          J_clean =
        mainBill (opposite (fun l : Fin n => R.r (l.val + 1)) (R.r 0))
          (rowRate (dual R.Q R.M) (fun τ => U τ p)
            (offsetPrice (m := fun _ : P => n + n) M L N r U p k))
          (localJet (m := fun _ : P => n + n) M L N p) := by
    have heq := mainBill_smul_cancel R.M R.Q V hV_pos hc_pos
      (offsetPrice (m := fun _ : P => n + n) M L N r U p k)
      (fun l : Fin n => R.r (l.val + 1)) (R.r 0)
      (localJet (m := fun _ : P => n + n) M L N p)
    have hU : (fun τ => U τ p) = fun τ k' => c_fill * doubled (V τ) k' := funext hV
    simpa only [J_clean, hU] using heq
  have hloss := RowProgram.rear_loss_joint R S T W ha hdp
    (fun l : Fin n => R.r (l.val + 1)) (R.r 0) V J_clean
    (fun i => Module.finrank ℚ K * Real.log (Q i))
    (offsetPrice (m := fun _ : P => n + n) M L N r U p k)
    (n * (R.r 0 * (Module.finrank ℚ K * δ))) hb'
  dsimp only at hchange hloss ⊢
  rw [hJ_eq, hchange] at hloss
  exact hloss

end RearFill

section RearExtension

variable (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
  (shift_fill : Fin G × Fin f₁ → ℕ)
  (band_fill : Fin G × Fin f₁ → Band)
  (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
  (hbound : ∀ x, band_fill x ≤ J₀.cover)
  (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
    Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
      ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "Cf" => markedFill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

theorem evenDepth_zero (n : ℕ) (H : ℝ) : evenDepth n H 0 = H := by
  simp [evenDepth]

theorem innerPoint_ordered (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    innerPoint n H ∈ orderedBox n H := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp only [innerPoint, evenDepth]
    have hmin : ((min (i.val + 1) (n + 1) : ℕ) : ℝ) ≤ ((min (j.val + 1) (n + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (min_le_min (Nat.add_le_add_right hij 1) le_rfl)
    have hq : 0 ≤ H / ((n : ℝ) + 1) := by positivity
    have hmul : ((min (i.val + 1) (n + 1) : ℕ) : ℝ) * (H / ((n : ℝ) + 1)) ≤
        ((min (j.val + 1) (n + 1) : ℕ) : ℝ) * (H / ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hmin hq
    linarith
  · simp only [innerPoint, evenDepth, Set.mem_Icc]
    have hmin_le : ((min (i.val + 1) (n + 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
      calc ((min (i.val + 1) (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
            Nat.cast_le.mpr (min_le_right _ _)
        _ = (n : ℝ) + 1 := by push_cast; rfl
    have hq : 0 ≤ H / ((n : ℝ) + 1) := by positivity
    have hprod_le : ((min (i.val + 1) (n + 1) : ℕ) : ℝ) * (H / ((n : ℝ) + 1)) ≤ H := by
      calc ((min (i.val + 1) (n + 1) : ℕ) : ℝ) * (H / ((n : ℝ) + 1))
          ≤ ((n : ℝ) + 1) * (H / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hmin_le hq
        _ = H := mul_div_cancel₀ H (by positivity)
    have hprod_nonneg : 0 ≤ ((min (i.val + 1) (n + 1) : ℕ) : ℝ) * (H / ((n : ℝ) + 1)) := by
      positivity
    exact ⟨sub_nonneg.mpr hprod_le, sub_le_self H hprod_nonneg⟩

theorem Split.rear_extension_fill {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    {b : ℕ} {p : Fin G} {u₀ : Fin r₄}
    {A₁ : Env Y₁} {A₂ : Env Y₂} [NeZero r₂]
    (F : Split E Λ A₁ A₂ b p u₀)
    (x : State E σ G r₄) (D₁ : ℝ) (L Q : Factor E r₂) (r_step : ℕ → ℝ)
    (P : History G σ → Packets E Λ G r₄ b) (W : WindowPrice.System E)
    (k : Λ → ℕ) (s : σ) {B_v H δ top : ℝ}
    (hx : Valid B_v H p.val x) (hf : P (x.basal p s).history = F.packets)
    (hB_v : 1 ≤ B_v) (hH : 0 ≤ H) (hr₀ : r_step 0 = H)
    (hh : (fun i => r_step (i.val + 1)) ∈ orderedBox r₂ H)
    (hm : ∀ (τ : E →+* ℂ) i j, ‖τ ((Q * L) i j : E)‖ ≤ B_v)
    (hb : 0 < b) (hw : 0 < F.ω)
    (q : Fin r₂ → ℕ)
    (hδ : 0 ≤ δ)
    (hγ : ∀ τ i, Real.log (lengthRow (stdFrame (dual Q L) τ (doubled (sz τ)))
        (dualOrder r₂ (.inl i))) ≤
      Real.log (lengthRow (stdFrame L τ (sz τ)) i) + Real.log (q i) + δ)
    (hdp : ∀ i, DepthRange ((F.program x D₁ L Q r_step).d i) top r_step) :
    let R := F.program x D₁ L Q r_step
    let h₀ := fun i => r_step (i.val + 1)
    Extension (child B_v H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0 (fun l =>
      W.C.cost (R.reverse (F.S l) (F.T l)) / F.scale -
        (W.C.cost (R.leftBase (F.S l)) / F.scale + W.C.cost (R.yTest (F.T l) 0) / F.scale) -
        rearBill (r_step 0) h₀ (rowRate L sz ((Cf).offset p (k l)))
          (fun j => Module.finrank ℚ E * Real.log (q j)) -
        (r₂ : ℝ) * (r_step 0 * (Module.finrank ℚ E * δ))) := by
  let h₁ := opposite (fun i : Fin r₂ => r_step (i.val + 1)) (r_step 0)
  let d₁ := (x.basal p s).history
  let z₁ := x.install p s (dual Q L) h₁
  have ht : Legal B_v H (dual Q L) h₁ := by
    have heqh₁ : h₁ = opposite (fun i => r_step (i.val + 1)) H := by simp [h₁, hr₀]
    rw [heqh₁]
    exact legal_dual L Q _ hB_v hH hh hm
  have hz := hx.install (s := s) (p := p) rfl ht
  have hu := fun i => (hz.test i).unit
  have h₀' := hx.fresh p le_rfl
  refine ⟨x.basal p s, z₁, child_intro rfl ht, Finset.expect_le Finset.univ_nonempty fun l _ => ?_⟩
  have hbox : ∀ j : Fin r₂, r_step (j.val + 1) ∈ Set.Icc 0 (r_step 0) := by
    intro j
    rw [hr₀]
    exact hh.2 j
  have hsz_pos : ∀ τ i, 0 < sz τ i := fun τ i => size_positive e _ (Real.exp_pos (-D₀)) τ i
  let c_fill := Real.exp (fillerLen band_fill p / Module.finrank ℚ E)
  have hc_pos : 0 < c_fill := Real.exp_pos _
  have hV : ∀ τ, (Cf).scale d₁ τ p = fun j' => c_fill * doubled (sz τ) j' := fun τ =>
    markedFill_scale_update A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
      x.history p s τ
  have hJet : ∀ i, Module.finrank ℚ E * Real.log c_fill ≤
      localJet z₁.mat ((Cf).ledger d₁) (Cf).N p (dualOrder r₂ (.inl i)) := by
    intro i
    have hlogc : Module.finrank ℚ E * Real.log c_fill = fillerLen band_fill p := by
      simp only [c_fill, Real.log_exp]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
    rw [hlogc]
    have hd₁_eq : d₁ p = some s := by
      change Function.update x.history p (some s) p = some s
      simp
    exact localJet_markedFill_ge A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
      z₁.mat (hu p) d₁ hd₁_eq _
  have hpc := paired_loss_fill p u₀ (F.program x D₁ L Q r_step) z₁.mat x.mat F.c D₁ x.step rfl rfl
    ((Cf).ledger d₁) (Cf).N (Cf).r ((Cf).scale d₁) W (x.mat_eq ..) h₀'.1
    (fun i => (hx.test i).unit) hu (x.mat_ne p s (dual Q L) h₁)
    (fun i => congrFun h₀'.2 i) (Cf).pos ((Cf).scale_pos _) ((Cf).order _)
    sz hsz_pos hc_pos hV hJet q hδ hγ hdp hbox hb hw F.packets.Φ F.packets.typed
    (F.joint x D₁ L Q r_step _ (x.mat_ne p s (dual Q L) h₁)) (F.S l) (F.T l) (k l) (F.base l)
  dsimp only at hpc
  rw [Menu.offset_eq (Cf) d₁ z₁.mat (k l) hu p] at hpc
  rw [Fintype.card_fin, hx.depth_insert rfl D₁, sub_nonpos, sub_le_iff_le_add]
  unfold pay
  have he : z₁.history = d₁ := rfl
  rw [he, hf]
  have hp₀ (i : Fintype _) (a' b' : _ → ℝ) :
      @price _ i a' b' = @price _ (@Pi.instFintype (Fin G) (fun _ => Fin r₄)
        (fun a b => Classical.propDecidable (a = b)) (Fin.fintype G) (fun _ => Fin.fintype r₄)) a' b' :=
    congrArg (fun I => @price _ I a' b') (Subsingleton.elim _ _)
  rw [hp₀, hp₀ _ (expected x.mat _ _ _ _ _) _] at hpc
  rw [show (rk : ℝ) + (rk : ℝ) = ((rk + rk : ℕ) : ℝ) from (Nat.cast_add rk rk).symm]
  exact hpc

theorem Split.rear_marked_fill {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    {b : ℕ} {B H δ a : ℝ} {p : Fin G} {u₀ : Fin r₄}
    {A₁ : Env Y₁} {A₂ : Env Y₂} [NeZero r₂]
    (F : Split E Λ A₁ A₂ b p u₀) (P : History G σ → Packets E Λ G r₄ b)
    (W : WindowPrice.System E) (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ) (s : σ)
    (L : Factor E r₂) (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x) (hf : P (x.basal p s).history = F.packets)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : Real.exp (3 * a ^ 3) ≤ B) (hb : 0 < b) (hw : 0 < F.ω)
    (hL : IsUnit L) (hboundL : ∀ (τ : E →ₐ[ℚ] ℂ) i j, ‖τ (L i j : E)‖ ≤ Real.exp (a ^ 2))
    (hD₀ : |D₀| ≤ a ^ 2)
    (hbase : ∀ j, |(packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)| ≤ a ^ 2)
    (q : Fin r₂ → ℕ) (hq : ∀ i, (q i : ℝ) ∈ Set.Icc (Real.exp (a ^ 3)) (Real.exp (2 * a ^ 3))) :
    ∃ Q : Factor E r₂, Q.IsLowerTriangular ∧ (∀ i, Q i i = q i) ∧ Q.det ≠ 0 ∧
      (∀ (τ : E →ₐ[ℚ] ℂ) i j, ‖τ ((Q * L) i j : E)‖ ≤ Real.exp (3 * a ^ 3)) ∧
      let R := F.program x D₁ L Q (evenDepth r₂ H)
      Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0 (fun l =>
        W.C.cost (R.reverse (F.S l) (F.T l)) / F.scale -
          (W.C.cost (R.leftBase (F.S l)) / F.scale + W.C.cost (R.yTest (F.T l) 0) / F.scale) -
          rearBill H (innerPoint r₂ H) (rowRate L sz ((Cf).offset p (k l)))
            (fun j => Module.finrank ℚ E * Real.log (q j)) -
          (r₂ : ℝ) * (H * (Module.finrank ℚ E * δ))) := by
  have hwid : ∀ τ i, sz τ i ∈ Set.Icc (Real.exp (-(a ^ 2))) (Real.exp (a ^ 2)) :=
    marked_width e D₀ hD₀ hbase
  have hstar : ∀ τ, sz (star τ) = sz τ := fun _ => rfl
  obtain ⟨Q, htri, hdiag, hdet, _, hboundQ, hγ⟩ := ha.2 L sz hL hboundL hwid hstar q hq
  have hmB : ∀ (τ : E →+* ℂ) i j, ‖τ ((Q * L) i j : E)‖ ≤ B :=
    fun τ i j => (hboundQ τ i j).trans hB
  have hB1 : 1 ≤ B := (Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg ha.1 3))).trans hB
  obtain ⟨top, hdp⟩ := F.depth_range x D₁ L hx hD hH Q
  refine ⟨Q, htri, hdiag, hdet, fun τ i j => hboundQ τ.toRingHom i j, ?_⟩
  have hext := F.rear_extension_fill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    x D₁ L Q (evenDepth r₂ H) P W k s hx hf hB1 hH (evenDepth_zero r₂ H) (innerPoint_ordered r₂ hH)
    hmB hb hw q hδ.le hγ hdp
  rw [evenDepth_zero r₂ H] at hext
  exact hext

end RearExtension

end MarkedFill

/-! ## Section 4: Shifted-`r` Sweep Wrappers (`overhead K + Δ₀`), `half_core_fill_shift`, and Polar Selection -/

section ShiftedSweep

variable {K Λ σ α β : Type} [Field K] [NumberField K] {G n b : ℕ}

/-- Multiplicatively shifted `r` weight parameterizing Obstruction 2 overhead `Δ₀`. -/
def shiftR (r : (K →+* ℂ) → ℝ) (Δ₀ : ℝ) (τ : K →+* ℂ) : ℝ :=
  Real.exp (Δ₀ / Module.finrank ℚ K) * r τ

theorem shiftR_pos (r : (K →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ) (Δ₀ : ℝ) (τ : K →+* ℂ) :
    0 < shiftR r Δ₀ τ :=
  mul_pos (Real.exp_pos _) (hr τ)

theorem size_shiftR [IsGalois ℚ K] {P : Type} [Fintype P] {m : P → ℕ}
    (r : (K →+* ℂ) → ℝ) (Δ₀ : ℝ) (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ)
    (τ : K →+* ℂ) (j : Word m) :
    size (shiftR r Δ₀) S τ j = Real.exp (Δ₀ / Module.finrank ℚ K) * size r S τ j := by
  unfold size shiftR
  ring

theorem expected_shiftR [IsGalois ℚ K] {P : Type} [Fintype P] {m : P → ℕ}
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (R : Ledger K P α β m) (N : ℕ)
    (r : (K →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ) (Δ₀ : ℝ)
    (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ) (k : ℕ) (j : Word m) :
    expected M R N (shiftR r Δ₀) S k j = expected M R N r S k j + Δ₀ := by
  unfold expected shiftR
  have hsum : (∑ τ : K →+* ℂ,
      (Real.log (Real.exp (Δ₀ / Module.finrank ℚ K) * r τ) +
        ∑ u, gamma M S τ u (j u) - Real.log ↑k)) =
      (∑ _ : K →+* ℂ, Δ₀ / (Module.finrank ℚ K : ℝ)) +
      ∑ τ : K →+* ℂ, (Real.log (r τ) + ∑ u, gamma M S τ u (j u) - Real.log ↑k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Real.log_mul (Real.exp_pos _).ne' (hr τ).ne', Real.log_exp]
    ring
  rw [hsum, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  ring

theorem original_shiftR [IsGalois ℚ K] {P : Type} [Fintype P] {m : P → ℕ}
    (R : Ledger K P α β m)
    (r : (K →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ) (Δ₀ : ℝ)
    (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ) (hS : ∀ τ i a, 0 < S τ i a)
    (k : ℕ) (j : Word m) :
    original R (shiftR r Δ₀) S k j = original R r S k j + Δ₀ := by
  unfold original
  have hsz_pos : ∀ τ : K →+* ℂ, 0 < size r S τ j := fun τ =>
    mul_pos (hr τ) (Finset.prod_pos fun i _ => hS τ i (j i))
  have hsum : (∑ τ : K →+* ℂ,
      (Real.log (size (shiftR r Δ₀) S τ j) - Real.log ↑k)) =
      (∑ _ : K →+* ℂ, Δ₀ / (Module.finrank ℚ K : ℝ)) +
      ∑ τ : K →+* ℂ, (Real.log (size r S τ j) - Real.log ↑k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [size_shiftR, Real.log_mul (Real.exp_pos _).ne' (hsz_pos τ).ne', Real.log_exp]
    ring
  rw [hsum, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  ring

theorem sweep_shiftR [IsGalois ℚ K] {P : Type} [Fintype P] [DecidableEq P] {m : P → ℕ}
    (M : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (𝓞 K))
    (R : Ledger K P α β m) (N : ℕ)
    (r : (K →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ) (Δ₀ : ℝ)
    (S : (K →+* ℂ) → ∀ i, Fin (m i) → ℝ) (k : ℕ)
    (f : (Word m → ℝ) → ℝ) (O₀ ε : ℝ) (l u : Word m → ℝ) :
    sweep (expected M R N (shiftR r Δ₀) S k) f O₀ ε l u ↔
      sweep (expected M R N r S k) f (O₀ + Δ₀) ε l u := by
  unfold sweep
  simp_rw [expected_shiftR M R N r hr Δ₀ S k]
  refine iff_of_eq (congrArg (fun z => f u - f l ≤ z + ε) (Finset.expect_congr rfl fun j _ => ?_))
  ring

/-- Replace `C.r` in a `Menu` with `shiftR C.r Δ₀` (leaving `R`, `N`, `ask`, `weight`, `ledger`, `scale` unchanged). -/
def Menu.withR (C : Menu K α β σ G n) (Δ₀ : ℝ) : Menu K α β σ G n :=
  { C with r := shiftR C.r Δ₀, pos := shiftR_pos C.r C.pos Δ₀ }

/-- Lift `SweepScale C k B top cap` to `C.withR Δ₀` with `cap + Δ₀` when `0 ≤ Δ₀`. -/
def SweepScale.withCap [IsGalois ℚ K] [Profiles] [NeZero n]
    {C : Menu K α β σ G n} {k : Λ → ℕ} {B top cap : ℝ}
    (s : SweepScale C k B top cap) (Δ₀ : ℝ) (hΔ : 0 ≤ Δ₀) :
    SweepScale (C.withR Δ₀) k B top (cap + Δ₀) where
  v := s.v
  Npos := s.Npos
  hB := s.hB
  prime := s.prime
  disc := s.disc
  short := s.short
  y := s.y
  lift := s.lift
  cop := s.cop
  kpos := s.kpos
  D := s.D
  pos := s.pos
  noise := s.noise
  basic := s.basic
  small := s.small
  wide := s.wide
  room := fun l τ => (s.room l τ).trans
    (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (C.pos τ).le (Real.one_le_exp (div_nonneg hΔ (Nat.cast_nonneg _))))
      (Finset.prod_nonneg fun i _ => (s.pos i).le))
  price := fun l => by
    have hlog : (∑ τ : K →+* ℂ, (Real.log ((C.withR Δ₀).r τ) - Real.log ↑(k l))) =
        (∑ τ : K →+* ℂ, (Real.log (C.r τ) - Real.log ↑(k l))) + Δ₀ := by
      have hs : (∑ τ : K →+* ℂ, (Real.log (shiftR C.r Δ₀ τ) - Real.log ↑(k l))) =
          (∑ _ : K →+* ℂ, Δ₀ / (Module.finrank ℚ K : ℝ)) +
          ∑ τ : K →+* ℂ, (Real.log (C.r τ) - Real.log ↑(k l)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [shiftR, Real.log_mul (Real.exp_pos _).ne' (C.pos τ).ne', Real.log_exp]
        ring
      rw [Menu.withR, hs, Finset.sum_const, Finset.card_univ, Embeddings.card, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
      ring
    unfold Menu.priceCap
    rw [hlog]
    have hab : |∑ τ : K →+* ℂ, (Real.log (C.r τ) - Real.log ↑(k l)) + Δ₀| ≤
        |∑ τ : K →+* ℂ, (Real.log (C.r τ) - Real.log ↑(k l))| + Δ₀ := by
      calc |∑ τ, (Real.log (C.r τ) - Real.log ↑(k l)) + Δ₀|
          ≤ |∑ τ, (Real.log (C.r τ) - Real.log ↑(k l))| + |Δ₀| := abs_add_le _ _
        _ = |∑ τ, (Real.log (C.r τ) - Real.log ↑(k l))| + Δ₀ := by rw [abs_of_nonneg hΔ]
    have hrc : ∀ p, (C.withR Δ₀).rateCap s.D p = C.rateCap s.D p := fun _ => rfl
    have hsp : |∑ τ : K →+* ℂ, (Real.log (C.r τ) - Real.log ↑(k l))| + ∑ p, C.rateCap s.D p ≤ cap :=
      s.price l
    simp_rw [hrc]
    linarith only [hab, hsp]
  top_pos := s.top_pos

/-- Shifted-`r` raw packet: relaxes `RawPacket.small` by the multiplicative factor `exp (Δ₀ / [K:ℚ])`. -/
structure RawPacketShift [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    (C : Menu K α β σ G n) (k : Λ → ℕ)
    (P : History G σ → Packets K Λ G n b) {B top cap : ℝ}
    (s : SweepScale C k B top cap) (a : History G σ) (Δ₀ : ℝ) where
  pure : ∀ l, ((P a).T l).Pure
  mass : ∀ u, ((P a).c u).J.mass = (P a).ω
  pos : 0 < (P a).ω
  X : (Fin G → Fin n) → Type
  [fin : ∀ j, Fintype (X j)]
  [ne : ∀ j, Nonempty (X j)]
  e : (P a).Y ≃ ∀ j, X j
  z : Fin b → ∀ j, X j → 𝓞 K
  value : ∀ u j x, datum (m := fun _ : Fin G => n) ((P a).Φ u) j x = z u j (e x j)
  small : ∀ u (τ : K →+* ℂ) j t,
    ‖τ (z u j t : K)‖ ≤ Real.exp (Δ₀ / Module.finrank ℚ K) *
      size (m := fun _ : Fin G => n) C.r (C.scale a) τ j / 2
  emits : ∀ l κ, 0 < κ → ∀ L : ScaledModel s.v κ, ∀ V : World L.series, ∀ x,
    V.Sees (((P a).T l).read L) x → ∀ u, ∀ t ∈ Set.Icc 0 top, ∀ q ∈ C.R.U,
      ∀ r ∈ C.R.slots q, ∀ j : Fin G → Fin n, 0 < (C.ledger a).q q r (j (C.R.pos q)) →
      Cold.Emits L V (C.R.τ q r) ((P a).c u).J
        (Cold.physical s.v.resPrime (C.R.shift q) (C.R.D q r))
        ((C.ledger a).q q r (j (C.R.pos q))) t
        (fun t w => datum (m := fun _ : Fin G => n) ((P a).Φ u) j (x t w))
  taps : ∀ l κ, 0 < κ → ∀ L : ScaledModel s.v κ, ∀ V : World L.series, ∀ x,
    V.Sees (((P a).T l).read L) x → ∀ u j, V.HasTapMod ((P a).c u) top (k l)
      (fun t w => datum (m := fun _ : Fin G => n) ((P a).Φ u) j (x t w))

attribute [instance] RawPacketShift.fin RawPacketShift.ne

/-- Upgrade any unshifted `RawPacket` to `RawPacketShift` when `0 ≤ Δ₀`. -/
def RawPacketShift.ofRaw [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {C : Menu K α β σ G n} {k : Λ → ℕ}
    {P : History G σ → Packets K Λ G n b} {B top cap : ℝ}
    {s : SweepScale C k B top cap} {a : History G σ}
    (r : RawPacket C k P s a) {Δ₀ : ℝ} (hΔ : 0 ≤ Δ₀) :
    RawPacketShift C k P s a Δ₀ where
  pure := r.pure
  mass := r.mass
  pos := r.pos
  X := r.X
  fin := r.fin
  ne := r.ne
  e := r.e
  z := r.z
  value := r.value
  small := fun u τ j t => (r.small u τ j t).trans
    (div_le_div_of_nonneg_right
      (le_mul_of_one_le_left
        (mul_nonneg (C.pos τ).le (Finset.prod_nonneg fun i _ => (C.scale_pos a τ i (j i)).le))
        (Real.one_le_exp (div_nonneg hΔ (Nat.cast_nonneg _))))
      (by norm_num))
  emits := r.emits
  taps := r.taps

/-- View a `RawPacketShift C ... Δ₀` identically as a `RawPacket (C.withR Δ₀) ...` with `s.withCap Δ₀ hΔ`. -/
def RawPacketShift.toRaw [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {C : Menu K α β σ G n} {k : Λ → ℕ}
    {P : History G σ → Packets K Λ G n b} {B top cap : ℝ}
    {s : SweepScale C k B top cap} {a : History G σ} {Δ₀ : ℝ}
    (r : RawPacketShift C k P s a Δ₀) (hΔ : 0 ≤ Δ₀) :
    RawPacket (C.withR Δ₀) k P (s.withCap Δ₀ hΔ) a where
  pure := r.pure
  mass := r.mass
  pos := r.pos
  X := r.X
  fin := r.fin
  ne := r.ne
  e := r.e
  z := r.z
  value := r.value
  small := fun u τ j t => by
    refine (r.small u τ j t).trans_eq ?_
    rw [← size_shiftR]
    rfl
  emits := r.emits
  taps := r.taps

/-- View a `RawPacket (C.withR Δ₀) ...` (with `s.withCap Δ₀ hΔ`) as `RawPacketShift C ... Δ₀`. -/
def RawPacketShift.ofMenuShift [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {C : Menu K α β σ G n} {k : Λ → ℕ}
    {P : History G σ → Packets K Λ G n b} {B top cap Δ₀ : ℝ}
    {s : SweepScale C k B top cap} {a : History G σ} {hΔ : 0 ≤ Δ₀}
    (r : RawPacket (C.withR Δ₀) k P (s.withCap Δ₀ hΔ) a) :
    RawPacketShift C k P s a Δ₀ where
  pure := r.pure
  mass := r.mass
  pos := r.pos
  X := r.X
  fin := r.fin
  ne := r.ne
  e := r.e
  z := r.z
  value := r.value
  small := fun u τ j t => by
    refine (r.small u τ j t).trans_eq ?_
    dsimp only [Menu.withR]
    rw [size_shiftR]
    rfl
  emits := r.emits
  taps := r.taps

/-- Regroup a `RawPacketShift` along a `Grouping`, preserving pure blank tests. -/
def RawPacketShift.regroup [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P Q : History G σ → Packets K Λ G n b} {C : Menu K α β σ G n} {k : Λ → ℕ}
    {B top cap Δ₀ : ℝ} {s : SweepScale C k B top cap} {a : History G σ}
    (r : RawPacketShift C k P s a Δ₀) (hΔ : 0 ≤ Δ₀)
    (g : Grouping (P a) (Q a)) (hp : ∀ l, ((Q a).T l).Pure) :
    RawPacketShift C k Q s a Δ₀ :=
  RawPacketShift.ofMenuShift ((r.toRaw hΔ).regroup g hp)

namespace Trial

/-- Shifted-`r` analogue of `Trial.Blocks` wrapping `RawPacketShift`. -/
structure BlocksShift {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ} {Δ₀ : ℝ}
    (p : Fin G) (t₀ : Fin (n + n)) (A₁ : Env X₁) (A₂ : Env Y₁)
    (r₀ : RawPacketShift C k P m a Δ₀) where
  left : X₁ ≃ ∀ d : OtherWords (m := fun _ : Fin G => n + n) p t₀ × Fin n,
    r₀.X (twinIndex p t₀ (d.1, .inl d.2))
  right : Y₁ ≃ ∀ d : OtherWords (m := fun _ : Fin G => n + n) p t₀ × Fin n,
    r₀.X (twinIndex p t₀ (d.1, .inr d.2))
  iso : (P a).A.IsIso (A₁.prod A₂)
    (r₀.e.trans (splitBox (twinIndex p t₀) left right).symm)
  S : Λ → Test K A₁
  T : Λ → Test K A₂
  tests : ∀ l, (P a).T l = (pairedTest (S l) (T l)).pull (Env.IsIso.local iso)

/-- Convert `Trial.BlocksShift` directly to `Trial.Blocks` over `C.withR Δ₀` when `0 ≤ Δ₀`. -/
def BlocksShift.toBlocks {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap Δ₀ : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ}
    {p : Fin G} {t₀ : Fin (n + n)} {A₁ : Env X₁} {A₂ : Env Y₁}
    {r₀ : RawPacketShift C k P m a Δ₀} (U_b : BlocksShift p t₀ A₁ A₂ r₀) (hΔ : 0 ≤ Δ₀) :
    Erdos137.Calibration.Edge.Trial.Blocks p t₀ A₁ A₂ (r₀.toRaw hΔ) where
  left := U_b.left
  right := U_b.right
  iso := U_b.iso
  S := U_b.S
  T := U_b.T
  tests := U_b.tests

noncomputable def BlocksShift.split {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap Δ₀ : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ}
    {p : Fin G} {t₀ : Fin (n + n)} {A₁ : Env X₁} {A₂ : Env Y₁}
    {r₀ : RawPacketShift C k P m a Δ₀} [Fintype X₁] [Nonempty X₁] [Fintype Y₁] [Nonempty Y₁]
    (U_b : BlocksShift p t₀ A₁ A₂ r₀) (hΔ : 0 ≤ Δ₀) : Split K Λ A₁ A₂ b p t₀ :=
  (U_b.toBlocks hΔ).split

def BlocksShift.blank {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap Δ₀ : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ}
    {p : Fin G} {t₀ : Fin (n + n)} {A₁ : Env X₁} {A₂ : Env Y₁}
    {r₀ : RawPacketShift C k P m a Δ₀}
    (U_b : BlocksShift p t₀ A₁ A₂ r₀)
    (u : Fin b) (d : OtherWords (m := fun _ : Fin G => n + n) p t₀ × Fin n) (y : Y₁) : 𝓞 K :=
  r₀.z u (twinIndex p t₀ (d.1, .inr d.2)) (U_b.right y d)

theorem BlocksShift.blank_eq_toBlocks {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap Δ₀ : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ}
    {p : Fin G} {t₀ : Fin (n + n)} {A₁ : Env X₁} {A₂ : Env Y₁}
    {r₀ : RawPacketShift C k P m a Δ₀}
    (U_b : BlocksShift p t₀ A₁ A₂ r₀) (hΔ : 0 ≤ Δ₀)
    (u : Fin b) (d : OtherWords (m := fun _ : Fin G => n + n) p t₀ × Fin n) (y : Y₁) :
    (U_b.toBlocks hΔ).blank u d y = U_b.blank u d y :=
  rfl

theorem BlocksShift.blank_eq_split {K X₁ Y₁ Λ σ : Type} [Field K] [NumberField K] {n b G : ℕ}
    {α β : Type} [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    {P : History G σ → Packets K Λ G (n + n) b}
    {C : Menu K α β σ G (n + n)} {k : Λ → ℕ} {B top cap Δ₀ : ℝ}
    {m : SweepScale C k B top cap} {a : History G σ}
    {p : Fin G} {t₀ : Fin (n + n)} {A₁ : Env X₁} {A₂ : Env Y₁}
    {r₀ : RawPacketShift C k P m a Δ₀} [Fintype X₁] [Nonempty X₁] [Fintype Y₁] [Nonempty Y₁]
    (U_b : BlocksShift p t₀ A₁ A₂ r₀) (hΔ : 0 ≤ Δ₀)
    (u : Fin b) (d : OtherWords (m := fun _ : Fin G => n + n) p t₀ × Fin n) (y : Y₁) :
    ((U_b.split hΔ).g u) (Pi.single d 1) y = U_b.blank u d y :=
  Erdos137.Calibration.Edge.Trial.single ((U_b.toBlocks hΔ).blank u) d y

end Trial

/-- Uniform packet data with shifted `r` bound. -/
structure PacketDataShift [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    (C : Menu K α β σ G n) (k : Λ → ℕ)
    (P : History G σ → Packets K Λ G n b) (W : WindowPrice.System K)
    {B top cap : ℝ} (s : SweepScale C k B top cap) (a : History G σ) (Δ₀ δ : ℝ)
    extends RawPacketShift C k P s a Δ₀ where
  uniform : ∀ l t, t ∈ Set.Icc 0 top →
    |W.C.cost (plain (m := fun _ : Fin G => n) (P a).c (P a).Φ (P a).typed ((P a).T l) t) /
      (b * (Fintype.card (Fin G → Fin n) : ℝ) * (P a).ω) -
      (P a).base l - t * C.slope (k l)| ≤ δ

/-- Shifted-`r` version of `sweep_bounds` producing `overhead K + Δ₀` when `0 ≤ Δ₀`. -/
theorem sweep_bounds_shift [IsGalois ℚ K] [Profiles] [NeZero n] [NeZero b]
    (C : Menu K α β σ G n) (k : Λ → ℕ)
    (P : History G σ → Packets K Λ G n b) (W : WindowPrice.System K)
    {B H top cap Δ₀ δ : ℝ} (s : SweepScale C k B top cap)
    (hΔ : 0 ≤ Δ₀) {i : ℕ} {x : State K σ G n}
    (hx : Valid B H i x) (p : PacketDataShift C k P W s x.history Δ₀ δ)
    (l : Λ) {D y : ℝ} (hH : 0 < H) (hy : 1 ≤ y)
    (hD : 2 * H * y ^ 3 ≤ D) (ht : D + G * H + 2 * H * y ^ 3 ≤ top) :
    Bounds D x.step (C.rates k x l) (pay P W x l) H y cap (overhead K + Δ₀) 0 δ := by
  let a := x.history
  have hu := fun i => (hx.test i).unit
  have hm := fun i => (hx.test i).small
  have hsound : Sound (m := fun _ => n) x.mat (C.ledger a) C.N s.v B :=
    ⟨hu, s.hB, hm, fun _ => s.prime, s.disc, s.short, C.order a⟩
  have hwide := tensor_lower (m := fun _ => n) x.mat (C.scale a) hu s.hB hm
    (C.scale_pos a) C.r C.pos s.D (fun i => (s.pos i).le) (C.wide a s.D s.wide) (s.room l)
  have hwide_shift : ∀ τ j, s.noise * (k l) ≤
      size (m := fun _ => n) (shiftR C.r Δ₀) (lengthAt x.mat (C.scale a)) τ j := by
    intro τ j
    refine (hwide τ j).trans ?_
    unfold size shiftR
    refine mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (C.pos τ).le (Real.one_le_exp (div_nonneg hΔ (Nat.cast_nonneg _))))
      (Finset.prod_nonneg fun q _ => (Real.exp_pos _).le)
  have hbound := C.expected_bound a x.mat s.D hu s.hB hm s.pos s.wide (k l)
  dsimp only [pay, Menu.rates]
  have eq : (fun a b : Fin G => Classical.propDecidable (a = b)) = instDecidableEqFin G :=
    Subsingleton.elim _ _
  refine clip_ready D x.step _ _ (fun i => (hx.test i).box.2) (fun i => (hx.test i).box.1)
    (fun j => (hbound j).trans (s.price l))
    (measured_mono (m := fun _ => n) x.mat (P a).c (P a).Φ (P a).typed ((P a).T l)
      W p.pos ((P a).base l)) hH hy hD (by simpa using ht) ?_ ?_
  · intro t ht'
    unfold discrepancy measured
    rw [eq]
    rw [uniform_cost (m := fun _ => n) x.mat (P a).c (P a).Φ (P a).typed ((P a).T l) W hu,
      common_price x.mat (C.ledger a) C.N C.r (C.scale a) (k l) hu C.pos
        (C.scale_pos a) (C.order a), C.original_mean a]
    exact p.uniform l t ht'
  intro d u hd hdu htop ha
  rw [eq]
  have hsmall : ∀ w (τ : K →+* ℂ) j t,
      ‖τ (p.z w j t : K)‖ ≤ size (m := fun _ : Fin G => n) (shiftR C.r Δ₀) (C.scale a) τ j / 2 := by
    intro w τ j t
    rw [size_shiftR]
    exact p.small w τ j t
  have hps := pack_sweep (m := fun _ => n) x.mat (C.ledger a) C.N (P a).c (P a).Φ (P a).typed
    ((P a).T l) W s.Npos hsound (p.pure l) d u hd hdu ha s.y s.lift (s.cop l) (s.kpos l)
    s.basic s.small (shiftR C.r Δ₀) (C.scale a) (shiftR_pos C.r C.pos Δ₀) (C.scale_pos a)
    (D := p.X) p.e p.z p.value hsmall hwide_shift ?_ ?_ p.mass p.pos (NeZero.pos _) ((P a).base l)
  · exact (sweep_shiftR x.mat (C.ledger a) C.N C.r C.pos Δ₀ (C.scale a) (k l) _
      (overhead K) 0 d u).mp (by convert hps)
  · exact fun κ hk L V z hz j i => p.emits l κ hk L V z hz j (u i)
      ⟨(hd i).trans (hdu i), htop i⟩
  exact fun κ hk L V z hz j i w => (p.taps l κ hk L V z hz j w).mono (htop i)

section CoordPiShift

attribute [local instance] Erdos137.Calibration.pageFintype

variable {ι₀ P Z : Type} [IsGalois ℚ K] [Profiles] [hn : NeZero n] [NeZero b]
  [Fintype Λ] [Nonempty Λ] [Fintype ι₀] [Fintype Z]
  {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {p₀ : PUnit.{1} → P → Fin b → ι₀}
  {weight : P → ℝ} {I : P → Fin b → Sector}
  {d : ℕ} {T : Finset P} {J : Sector}

/-- Shifted-`r` version of `UpFinalPlanPi.globalPackets_select` with `overhead K + Δ₀`. -/
theorem globalPackets_select_shift [Fintype σ] [Nonempty σ]
    (C : Menu K α β σ G n)
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (c : Fin b → Cut) (hc : ∀ u, J ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System K)
    {B H D cap Δ₀ η ε ζ ρ : ℝ} {g : ℕ}
    (hΔ : 0 ≤ Δ₀)
    (s : SweepScale C k B top cap)
    (data : ∀ i ≤ G, ∀ a : History G σ, (∀ q, a q = none ↔ i ≤ q.val) →
      RawPacketShift C k (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) s a Δ₀)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω) (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ)
    (hu : top ≤ levelTop H₀ d)
    (hv : ∀ l ∈ T, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
    (hcop : ∀ p s' i l', passes p s' i = [] ∨ legal (passes p s' i) (k l'))
    (hstep : ∀ p a, Filled p.val a → ∀ s' i, passes p s' i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩,
        total (F₀ (sliceWord p ⟨0, NeZero.pos n⟩ i w))
          (coordTape init₀ passes a (sliceWord p ⟨0, NeZero.pos n⟩ i w)) (passes p s' i) ≤
      ρ * pageScale (m := fun _ : Fin G => n) p ⟨0, NeZero.pos n⟩ b ω)
    (initial : ∀ l, -ζ ≤ Packets.error W
      (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 (fun _ => none)) l (C.slope (k l)) (top / 2))
    (ends : ∀ i ≤ G, ∀ a : History G σ, Filled i a → ∀ l,
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) 0 ≤ ε ∧
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a) l (C.slope (k l)) top ≤ ε)
    (hH : 0 < H) (hg : 1 ≤ (g : ℝ)) (hG : G = g ^ 8)
    (hcap : (G : ℝ) * H ≤ cap) (hcap' : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ cap)
    (hD : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ D) (ht : D + G * H + 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ top)
    (hgap : 2 * remainder H ((g : ℝ) ^ 2) cap (overhead K + Δ₀) 0 (ε + 2 * (ζ + G * ρ)) < (G : ℝ) * η) :
    ∃ p : Fin G, ∃ x : State K σ G n, Valid B H p.val x ∧
      ∀ ξ Δ, Extension (child B H) State.step (C.rates k)
          (pay (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) W) D p.val x ξ Δ →
        (𝔼 l, Δ l) ≤ (n : ℝ) * (η + ρ) + ξ := by
  let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
  have hd : 0 < D := lt_of_lt_of_le (by positivity) hD
  have htop : 0 < top := lt_of_lt_of_le (by positivity) ht
  have hdtop : D + G * H ≤ top := (le_add_of_nonneg_right (by positivity)).trans ht
  have hmid_top : top / 2 ≤ top := by linarith only [htop]
  have hprop : ∀ l i, i ≤ G → ∀ a : History G σ, Filled i a →
      Packets.error W (P_fn (fun _ => none)) l (C.slope (k l)) (top / 2) - i * ρ ≤
        Packets.error W (P_fn a) l (C.slope (k l)) (top / 2) := by
    intro l i hi a ha
    induction i generalizing a with
    | zero =>
      have he : a = fun _ => none := funext fun q => (ha q).mpr (Nat.zero_le _)
      simp [he]
    | succ i ih =>
      let p : Fin G := ⟨i, hi⟩
      have hp : a p ≠ none := fun h => Nat.not_succ_le_self i ((ha p).mp h)
      obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists.mp hp
      let a' := Function.update a p none
      have hf : Filled i a' := by
        intro q
        by_cases h : q = p
        · subst q; simp [a', p]
        have hn : q.val ≠ i := fun hh => h (Fin.ext hh)
        unfold a'
        rw [Function.update_of_ne h, ha q]
        omega
      have he : Function.update a' p (some s') = a := by simp [a', ← hs']
      have hstep' := globalPackets_error_step init₀ passes F₀ hs₀ c hc k top ω base0 W
        ht₀ hω hu hv hcop hρ hstep p a' hf s' l (C.slope (k l)) hmid_top
      rw [he] at hstep'
      rw [Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact (sub_le_sub (ih (by omega) a' hf) le_rfl).trans hstep'
  have hr_ov₀ : 0 ≤ overhead K :=
    Finset.sum_nonneg fun _ _ => add_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hr_ov : 0 ≤ overhead K + Δ₀ := add_nonneg hr_ov₀ hΔ
  have hy : 1 ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg
  have hcmp : Comparison P_fn W B H D ρ :=
    globalPackets_comparison init₀ passes F₀ hs₀ c hc k top ω base0 W ht₀ hdtop hω hu hv hcop hρ hstep
  have hpd : ∀ i ≤ G, ∀ a : History G σ, Filled i a →
      PacketDataShift C k P_fn W s a Δ₀ (ε + 2 * (ζ + G * ρ)) := by
    intro i hi a ha
    let u := data i hi a ha
    refine ⟨u, fun l x hx => ?_⟩
    have hh := hprop l i hi a ha
    refine reflected_bound htop (by positivity)
      (Packets.error_convex W (P_fn a) l (C.slope (k l)) top u.pos)
      (ends i hi a ha l).1 (ends i hi a ha l).2 ?_ hx
    linarith only [hh, initial l, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ G) hρ]
  obtain ⟨p, x, hx, _, he⟩ := selected P_fn W C k s.hB hH hg hG hcap hcap' hr_ov
    (fun i hi x hx l => sweep_bounds_shift C k P_fn W s hΔ hx (hpd i hi x.history hx.used) l hH hy hD ht)
    hcmp hgap
  exact ⟨p, x, hx, by simpa using he⟩

end CoordPiShift

end ShiftedSweep

/-! ## Section 5: `half_core_fill_shift` and Polar Selection with Shifted `r` -/

section FillCore
variable {b : ℕ}

open ProbeCalculus.BProbe Erdos137.Scalar.Frame.Clear

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))

set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card (I₀ ⊕ C₀)
local notation "r₂" => (rk + rk)
local notation "r₄" => (r₂ + r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N := C₀) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
  (shift_fill : Fin G × Fin f₁ → ℕ)
  (band_fill : Fin G × Fin f₁ → Band)
  (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
  (hbound : ∀ x, band_fill x ≤ J₀.cover)
  (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
    Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
      ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "Cf" => markedFill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

omit [DecidableEq J] in
theorem asks_castAdd (a : slots₀) (i : Fin r₂) :
    asks A e a (Fin.castAdd r₂ i) = meshOrder A.m q₀ e a i := by
  simp [asks, D5.transport]

omit [DecidableEq J] in
theorem asks_natAdd (a : slots₀) (i : Fin r₂) :
    asks A e a (Fin.natAdd r₂ i) = 0 := by
  simp [asks, D5.transport]

theorem markedFill_credit_right_const (d : History G σ) {p : Fin G} {s : σ}
    (hp : d p = some s) (i : Fin r₂) :
    (Cf).credit d p (Fin.natAdd r₂ i) = fillerLen band_fill p := by
  rw [markedFill_credit_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr d p (Fin.natAdd r₂ i)]
  have his : (d p).isSome = true := by simp [hp]
  have hC0 : (C).credit d p (Fin.natAdd r₂ i) = 0 := by
    unfold Menu.credit Menu.ledger marked Grid.menu meshLedger
    refine Finset.sum_eq_zero fun u _ => ?_
    dsimp only
    split_ifs with hpu
    · refine Finset.sum_eq_zero fun a _ => ?_
      have hu1 : u.1 = p := hpu
      rw [hu1, hp]
      simp only [Option.elim_some]
      split_ifs
      · rw [asks_natAdd, Nat.cast_zero, zero_mul]
      · simp
    · rfl
  simp only [his, ite_true, hC0, add_zero]

theorem markedFill_scale_right_eq (d : History G σ) {p : Fin G} {s : σ}
    (hp : d p = some s) (τ : E →+* ℂ) (i : Fin r₂) :
    (Cf).scale d τ p (Fin.natAdd r₂ i) =
      Real.exp (fillerLen band_fill p / Module.finrank ℚ E) := by
  unfold Menu.scale
  rw [markedFill_blank_weight, zero_add,
    markedFill_credit_right_const A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr d hp i]

/-- Shifted-`r` blank-digit decomposition at `a₀ = (x.basal p s).history`. -/
structure Half.DigitsShift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype σ] [Nonempty σ] [NeZero r₂] {b : ℕ}
    {A₁ : Env Y₁} {A₂ : Env Y₂}
    (p : Fin G) (u₀ : Fin r₄) (x : State E σ G r₄)
    (F : σ → Split E Λ A₁ A₂ b p u₀) (s : σ) (Δ₀ : ℝ) where
  box : Word (Half.width p r₂) → Type
  [finite : ∀ w, Fintype (box w)]
  [inh : ∀ w, Nonempty (box w)]
  perm : Fin b → Y₂ ≃ ∀ w, box w
  z : Fin b → ∀ w, box w → 𝓞 E
  value : ∀ u w y, datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w y =
    z u w (perm u y w)
  size_le : ∀ u (τ : E →+* ℂ) w y,
    ‖τ (z u w y : E)‖ ≤ size (shiftR (Cf).r Δ₀)
      (Half.scales p (fun i => Fin.natAdd r₂ i) (Cf) (x.basal p s).history) τ w / 2

attribute [instance] Half.DigitsShift.finite Half.DigitsShift.inh

theorem size_embed_markedFill_eq (p : Fin G) (s : σ) (x : State E σ G r₄)
    (Δ₀ : ℝ) (τ : E →+* ℂ) (w : Word (Half.width p r₂)) :
    size (m := fun _ : Fin G => r₄) (shiftR (Cf).r Δ₀) ((Cf).scale (x.basal p s).history) τ (Half.embed p w) =
      size (shiftR (Cf).r Δ₀) (Half.scales p (fun i => Fin.natAdd r₂ i) (Cf) (x.basal p s).history) τ w := by
  refine congrArg (shiftR (Cf).r Δ₀ τ * ·) (Finset.prod_congr rfl fun q _ => ?_)
  by_cases hq : q = p
  · subst q
    simp only [Half.embed, Half.scales, Half.liftAt, dite_true]
    have ha₀ : (x.basal p s).history p = some s := by
      change Function.update x.history p (some s) p = some s; simp
    rw [markedFill_scale_right_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr _ ha₀,
      markedFill_scale_right_eq A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr _ ha₀]
  · unfold Half.embed Half.scales
    rw [Half.lift_off p _ q hq, Half.lift_off p _ q hq]

/-- Construct `Half.DigitsShift` directly from a `RawPacketShift Cf ...` at `(x.basal p s).history`. -/
def Half.digits_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype Λ] [Nonempty Λ] [Profiles] [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {p : Fin G} {u₀ : Fin r₄}
    (x : State E σ G r₄) (F : σ → Split E Λ A₁ A₂ b p u₀) (s : σ)
    (P : History G σ → Packets E Λ G r₄ b) (ks : Λ → ℕ)
    {B₁ top cap Δ₀ : ℝ} (m : SweepScale (Cf) ks B₁ top cap)
    (hf : P (x.basal p s).history = (F s).packets)
    (r₀ : RawPacketShift (Cf) ks P m (x.basal p s).history Δ₀)
    (Z_box : Word (Half.width p r₂) → Type)
    [∀ w, Fintype (Z_box w)] [∀ w, Nonempty (Z_box w)]
    (E_iso : Y₂ ≃ ∀ w, Z_box w)
    (z_map : Fin b → ∀ w, Z_box w → 𝓞 E)
    (hz : ∀ u w y, datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w y =
      z_map u w (E_iso y w)) :
    Half.DigitsShift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr p u₀ x F s Δ₀ where
  box := Z_box
  perm := fun _ => E_iso
  z := z_map
  value := hz
  size_le := by
    intro u τ w y
    let a := Classical.arbitrary Y₁
    let Y₀ := Function.update (fun q => Classical.arbitrary (Z_box q)) w y
    have ho : E_iso (E_iso.symm Y₀) w = y := by
      rw [E_iso.apply_symm_apply]
      exact Function.update_self ..
    have hval := hz u w (E_iso.symm Y₀)
    rw [ho] at hval
    have hu : ∀ y', ‖τ (datum (m := fun _ : Fin G => r₄) ((P (x.basal p s).history).Φ u)
        (Half.embed p w) y' : E)‖ ≤
        size (m := fun _ : Fin G => r₄) (shiftR (Cf).r Δ₀) ((Cf).scale (x.basal p s).history) τ (Half.embed p w) / 2 := by
      intro y'
      rw [r₀.value, size_shiftR]
      exact r₀.small u τ _ _
    rw [hf] at hu
    rw [← hval, ← Half.blank_datum p u₀ F s u w a]
    refine (hu (a, E_iso.symm Y₀)).trans_eq ?_
    rw [size_embed_markedFill_eq]

theorem Half.wide_fill_shift {Λ : Type} [Fintype σ] [NeZero r₂]
    (p : Fin G) (k : Λ → ℕ) {B H top cap Δ₀ : ℝ}
    (s : SweepScale (Cf) k B top cap) (x : State E σ G r₄) (st : σ)
    (hΔ : 0 ≤ Δ₀) (hx : Valid B H p.val x) (hH : 0 ≤ H)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hnoise : Half.noise s.v ρ (Cf).N ≤ s.noise) (j : Λ) :
    ∀ τ w, Half.noise s.v ρ (Cf).N * (k j) ≤
      size (shiftR (Cf).r Δ₀) (lengthAt (Half.factors p x)
        (Half.scales p (fun i => Fin.natAdd r₂ i) (Cf) (x.basal p st).history)) τ w := by
  let θ := fun i : Fin r₂ => Fin.natAdd r₂ i
  have hm := Half.factor_legal p x hx s.hB hH
  refine tensor_lower (Half.factors p x) (Half.scales p θ (Cf) (x.basal p st).history)
    (fun q => (hm q).unit) s.hB (fun q => (hm q).small)
    (Half.scales_pos p θ (Cf) _) (shiftR (Cf).r Δ₀) (shiftR_pos _ (Cf).pos Δ₀) s.D
    (fun q => (s.pos q).le) ?_ ?_
  · intro τ q i
    have hq := Half.width_le (n := r₂) p q
    have hB := zero_le_one.trans s.hB
    have hp := (s.pos q).le
    refine le_trans ?_ ((Cf).wide (x.basal p st).history s.D s.wide τ q (Half.liftAt p θ q i))
    apply mul_le_mul (Half.invCap_mono E s.hB hq)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) hp) (by positivity)
    unfold invCap Erdos137.Scalar.Frame.Reverse.ceilingDet
    positivity
  · intro τ
    have hr' := (mul_le_mul_of_nonneg_right hnoise (Nat.cast_nonneg _)).trans (s.room j τ)
    refine hr'.trans ?_
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left ((Cf).pos τ).le (Real.one_le_exp (div_nonneg hΔ (Nat.cast_nonneg _))))
      (Finset.prod_nonneg fun i _ => (s.pos i).le)

theorem Half.prior_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype Λ] [Nonempty Λ] [Profiles] [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {p : Fin G} {u₀ : Fin r₄}
    (x : State E σ G r₄) (D₁ H : ℝ) (F : σ → Split E Λ A₁ A₂ b p u₀) (s : σ) (j : Λ)
    (P : History G σ → Packets E Λ G r₄ b) (ks : Λ → ℕ)
    {B₁ top cap Δ₀ : ℝ} (m : SweepScale (Cf) ks B₁ top cap)
    (hx : Valid B₁ H p.val x) (hD : 0 ≤ D₁) (hH : 0 ≤ H)
    (htop : D₁ + G * H + H ≤ top)
    (hf : P (x.basal p s).history = (F s).packets)
    (r₀ : RawPacketShift (Cf) ks P m (x.basal p s).history Δ₀) :
    let a₀ := (x.basal p s).history
    let R₀ := Half.ledger p (fun i => Fin.natAdd r₂ i) (Cf) a₀
    let endpoints := Half.level p u₀ x D₁ (H / 2 + (Fintype.card σ : ℝ)⁻¹ * (H / 2))
    ∀ κ > 0, ∀ L : ScaledModel m.v κ, ∀ u : Fin b,
      (∀ W : World L.series, ∀ y, W.Sees (((F s).T j).read L) y → ∀ i w,
        W.HasTapMod ((F s).c u) (endpoints i) (ks j)
          (fun a z => datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w (y a z))) ∧
      (∀ W : World L.series, ∀ y, W.Sees (((F s).T j).read L) y → ∀ i,
        ∀ a ∈ R₀.U, ∀ b' ∈ R₀.slots a, ∀ l', 0 < R₀.q a b' l' →
        ∀ w : Word (Half.width p r₂), w (R₀.pos a) = l' →
        Cold.Emits L W (R₀.τ a b') ((F s).c u).J
          (Cold.physical m.v.resPrime (R₀.shift a) (R₀.D a b'))
          (R₀.q a b' l') (endpoints i)
          (fun y₁ z => datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w (y y₁ z))) := by
  intro a₀ R₀ endpoints
  have hu₀ := Half.step_le (σ := σ) H hH
  have hm : ∀ w : Word (Half.width p r₂), endpoints w ∈ Set.Icc 0 top := fun w => by
    have h := Half.lane_bounds p u₀ x hx hD (Half.restore p u₀ w)
    exact ⟨add_nonneg h.1 (add_nonneg (by positivity) hu₀.1),
      (add_le_add h.2 (by linarith only [hu₀.2] : H / 2 + (Fintype.card σ : ℝ)⁻¹ * (H / 2) ≤ H)).trans htop⟩
  let z_arb := Classical.arbitrary Y₁
  intro κ hκ L u
  constructor
  · intro W y hy i w
    have h := r₀.taps j κ hκ L
    rw [hf] at h
    have ht' := h W _ (Half.see_pair p u₀ F s m.v j L W z_arb y hy) u (Half.embed p w)
    have h_eq : ∀ a z',
        datum (m := fun _ : Fin G => r₄) ((F s).packets.Φ u) (Half.embed p w) (z_arb, y a z') =
        datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w (y a z') :=
      fun _ _ => Half.blank_datum p u₀ F s u w _ _
    simp_rw [h_eq] at ht'
    exact ht'.mono (hm i).2
  · intro W y hy i a ha b' hb' l' hpos w hw
    have hq_eq : R₀.q a b' (w (R₀.pos a)) =
        ((Cf).ledger a₀).q a b' (Half.embed p w (R₀.pos a)) := by
      by_cases hp_eq : (Cf).R.pos a = p
      · rcases a with u_a | v_a
        · have hb'_in : b' ∈ (Cf).R.slots (.inl u_a) := hb'
          rcases Finset.mem_image.mp hb'_in with ⟨a', _, rfl⟩
          exfalso
          have hq0 : R₀.q (.inl u_a) (.inl a') l' = 0 := by
            change ((Cf).ledger a₀).q (.inl u_a) (.inl a')
              (Half.liftAt p (fun i => Fin.natAdd r₂ i) ((Cf).R.pos (.inl u_a)) l') = 0
            simp only [Half.liftAt, hp_eq, ↓reduceDIte]
            dsimp only [Menu.ledger, markedFill]
            simp only [Sum.elim_inl]
            cases a₀ u_a.1 with
            | none => rfl
            | some z =>
              dsimp only [Option.elim_some]
              split_ifs
              · exact asks_natAdd A e a' _
              · rfl
          rw [hq0] at hpos
          exact Nat.lt_irrefl 0 hpos
        · dsimp only [R₀, Half.ledger, Menu.ledger, markedFill]
          cases a₀ ((Prod.fst ⊕ᵥ Prod.fst) (.inr v_a)) <;> rfl
      · simp only [R₀, Half.ledger, Half.embed, Half.lift_off p _ _ hp_eq]
    have he := r₀.emits j κ hκ L
    rw [hf] at he
    have hp' := he W _ (Half.see_pair p u₀ F s m.v j L W z_arb y hy) u (endpoints i) (hm i)
      a ha b' hb' (Half.embed p w) (by
        change 0 < ((Cf).ledger a₀).q a b' (Half.embed p w (R₀.pos a))
        rw [← hq_eq, hw]
        exact hpos)
    have h_eq : ∀ a_1 z',
        datum (m := fun _ : Fin G => r₄) ((F s).packets.Φ u) (Half.embed p w) (z_arb, y a_1 z') =
        datum (m := Half.width p r₂) (Half.repack p u₀ ((F s).g u)) w (y a_1 z') :=
      fun _ _ => Half.blank_datum p u₀ F s u w _ _
    simp_rw [h_eq] at hp'
    rw [← hw, hq_eq]
    exact hp'

theorem active_jet_fill [Fintype σ] [Nonempty σ] {p : Fin G} (d₀ : History G σ) (s : σ)
    (M : σ → Factor E r₂) (i : σ) :
    let R₀ := Half.ledger p (fun i : Fin r₂ => Fin.natAdd r₂ i) (Cf) d₀
    let U_fill : Finset (β_fill G σ f₁) := Finset.univ.image (fun z => Sum.inl (p, z))
    let l_fill : β_fill G σ f₁ → σ := fun k => match k with | .inl (_, z) => z | .inr _ => s
    let q_fill : β_fill G σ f₁ → α_fill E A.m → Fin r₂ → ℕ :=
      fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0
    jetRate R₀ (Cf).N U_fill l_fill q_fill M i = physicalJet A.m q₀ N₀ e (M i) := by
  intro R₀ U_fill l_fill q_fill
  have hu : Set.InjOn l_fill (U_fill : Set (β_fill G σ f₁)) := by
    intro a ha b hb he
    rcases Finset.mem_image.mp ha with ⟨za, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨zb, _, rfl⟩
    have hze : za = zb := he
    subst hze
    rfl
  funext j
  have hi_mem : Sum.inl (p, i) ∈ U_fill := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [jetRate_one R₀ U_fill l_fill q_fill M i (Sum.inl (p, i)) hi_mem rfl hu j]
  change (∑ a ∈ (Finset.univ : Finset slots₀).image Sum.inl,
      pivotSum (M i) (selectors E (q_fill (.inl (p, i)) a)) (max N₀ 1) j *
        (R₀.D (.inl (p, i)) a).len) = _
  rw [Finset.sum_image (fun x _ y _ h => Sum.inl.inj h)]
  have hq_eq : ∀ x : slots₀, q_fill (.inl (p, i)) (.inl x) = meshOrder A.m q₀ e x := fun _ => rfl
  have hD_eq : ∀ x : slots₀, R₀.D (.inl (p, i)) (.inl x) =
      (A.m.band x.2).scale (J₀.band (p, i)).lo (J₀.band (p, i)).pos := fun _ => rfl
  simp_rw [hq_eq, hD_eq]
  have hsum : (∑ a : slots₀,
      pivotSum (M i) (selectors E (meshOrder A.m q₀ e a)) (max N₀ 1) j *
        ((A.m.band a.2).scale (J₀.band (p, i)).lo (J₀.band (p, i)).pos).len) =
      ∑ a : slots₀,
      pivotSum (M i) (selectors E (meshOrder A.m q₀ e a)) N₀ j *
        ((A.m.band a.2).scale (J₀.band (p, i)).lo (J₀.band (p, i)).pos).len := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pivotSum_eq_of_le (M i) (meshOrder A.m q₀ e a) (marked_order_le A e a) (le_max_left N₀ 1) j]
  change _ = physicalJet A.m q₀ N₀ e (M i) j
  rw [hsum]
  simp only [Band.len_scale]
  exact mesh_pivots A.m q₀ N₀ e (M i) j

set_option maxHeartbeats 2400000 in
/-- Shifted-`r` `Half.core` at `a₀ = (x.basal p s).history` with `R₀ := Half.ledger p (Fin.natAdd r₂) Cf a₀`,
`S₀ := Half.scales p (Fin.natAdd r₂) Cf a₀`, `r' := shiftR Cf.r Δ₀`, and `U_fill := univ.image (inl (p, ·))`.
Overhead is `step * r₂ * (overhead E + Δ₀)`. -/
theorem half_core_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {p : Fin G} {u₀ : Fin r₄}
    (x : State E σ G r₄) (D₁ H : ℝ) (F : σ → Split E Λ A₁ A₂ b p u₀) (s : σ)
    (P : History G σ → Packets E Λ G r₄ b) (k : Λ → ℕ)
    {B₁ top cap Δ₀ : ℝ} (m : SweepScale (Cf) k B₁ top cap)
    (ρ : σ × Fin r₂ → FinPlace E)
    (j : Λ) (M Q : σ → Factor E r₂) (W : WindowPrice.System E)
    (hΔ : 0 ≤ Δ₀) (hx : Valid B₁ H p.val x) (hD : 0 ≤ D₁) (hH : 0 ≤ H)
    (hB : 1 ≤ B₁) (hv : (2 * B₁) ^ (3 ^ r₄ * Module.finrank ℚ E) < m.v.resPrime.val)
    (hdisc : m.v.abv (discr E) = 1)
    (hshort : (Cf).R.envelope.hi ≤ m.v.resPrime.val * (Cf).R.envelope.lo)
    (htop : D₁ + G * H + H ≤ top)
    (hb : 0 < b) (hw : 0 < (F s).ω) (hmass : ∀ u, ((F s).c u).J.mass = (F s).ω)
    (hc : ∀ i, (F i).Shared (F s))
    (hblank : ((F s).T j).Pure) (hleft : ∀ i, ((F i).S j).Pure)
    (hM : ∀ i, IsUnit (M i)) (hl : ∀ i, (Q i).IsLowerTriangular) (hi : ∀ i, (Q i).det ≠ 0)
    (hd : ∀ i r', Q i r' r' = (ρ (i, r')).resPrime.val)
    (hu : ∀ i (τ : E →ₐ[ℚ] ℂ) r' z, ‖τ ((Q i * M i) r' z : E)‖ ≤ B₁)
    (hor : Half.Orbit m.v ρ (k j)) (hk : (k j).Coprime m.v.resPrime.val) (hk₀ : 0 < k j)
    (hf : P (x.basal p s).history = (F s).packets)
    (r₀ : RawPacketShift (Cf) k P m (x.basal p s).history Δ₀)
    (T : Half.DigitsShift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr p u₀ x F s Δ₀)
    (hnoise : Half.noise m.v ρ (Cf).N ≤ m.noise)
    (ha : Half.ActiveReads p u₀ x D₁ H F s (Cf) m.v
      (Finset.univ.image (fun z => Sum.inl (p, z)))
      (fun u => match u with | .inl (_, z) => z | .inr _ => s)
      (fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0) j) :
    let step := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
    (F s).rightPay W x D₁ (H / 2 + step) j -
      (step * (((r₂ : ℕ) : ℝ) * (Cf).offset p (k j)) -
        (𝔼 i, extraBill H (innerPoint r₂ H) (physicalJet A.m q₀ N₀ e (M i)) (residueRate ρ i)) / 2 +
        step * ((r₂ : ℕ) : ℝ) * (overhead E + Δ₀)) ≤
      (𝔼 i, (F i).frontPay W x D₁ H (M i) (Q i) j) / 2 +
      (𝔼 i, (F i).rearPay W x D₁ H (M i) (Q i) j) / 2 -
      (𝔼 i, (F i).leftMid W x D₁ H j) := by
  have : Nonempty (OtherWords (m := fun _ : Fin G => r₄) p u₀) := ⟨⟨fun _ => u₀, rfl⟩⟩
  have : ∀ q : Fin G, NeZero (Half.width p r₂ q) := fun q =>
    ⟨by by_cases hq : q = p <;> simp [Half.width, hq, NeZero.ne]⟩
  let a₀ := (x.basal p s).history
  let R₀ := Half.ledger p (fun i : Fin r₂ => Fin.natAdd r₂ i) (Cf) a₀
  let S₀ := Half.scales p (fun i : Fin r₂ => Fin.natAdd r₂ i) (Cf) a₀
  let W₀ := Half.factors p x
  let Φ₀ := fun u => Half.repack p u₀ ((F s).g u)
  let ℓ₀ := fun i => ((F i).program x D₁ 0 0 0).Φ
  let G₀ := ((F s).program x D₁ 0 0 0).Ψ
  let h₀ := evenDepth r₂ H
  let step := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
  let endpoints := Half.level p u₀ x D₁ (H / 2 + step)
  let U_fill : Finset (β_fill G σ f₁) := Finset.univ.image (fun z => Sum.inl (p, z))
  let l_fill : β_fill G σ f₁ → σ := fun u => match u with | .inl (_, z) => z | .inr _ => s
  let q_fill : β_fill G σ f₁ → α_fill E A.m → Fin r₂ → ℕ :=
    fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0
  have hr₀ : h₀ 0 = H := by simp [h₀, evenDepth]
  have hu₀ := Half.step_le (σ := σ) H hH
  have hmax : ∀ w : Word (Half.width p r₂), endpoints w ≤ D₁ + G * H + H := fun w => by
    have hstep : step ≤ H / 2 := hu₀.2
    exact add_le_add (Half.lane_bounds p u₀ x hx hD _).2 (by linarith only [hstep])
  have hn : ∀ w : Word (Half.width p r₂), 0 ≤ Half.level p u₀ x D₁ (H / 2) w := fun w =>
    add_nonneg (Half.lane_bounds p u₀ x hx hD _).1 (by positivity)
  have hpr : (2 * B₁) ^ (3 ^ r₂ * Module.finrank ℚ E) < m.v.resPrime.val := by
    have h := Half.prime_le (n := r₂) p E hB p
    rw [Half.width_here] at h
    exact h.trans_lt hv
  have hsnd := Half.sound p (fun i : Fin r₂ => Fin.natAdd r₂ i) (Cf) a₀ x hx hB hH hv hdisc hshort
  have hU : U_fill ⊆ R₀.U := by
    intro a ha_mem
    rcases Finset.mem_image.mp ha_mem with ⟨z, _, rfl⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, z), J₀.full p z, rfl⟩)
  have h0 : ∀ a ∈ U_fill, ∀ b' ∈ R₀.slots a, ∀ i, R₀.q a b' i = 0 := by
    intro a ha_mem b' hb' i
    rcases Finset.mem_image.mp ha_mem with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨a', _, rfl⟩
    change ((Cf).ledger a₀).q (.inl (p, z)) (.inl a')
      (Half.liftAt p (fun i => Fin.natAdd r₂ i) ((Cf).R.pos (.inl (p, z))) i) = 0
    dsimp only [Half.liftAt]
    split_ifs with h_eq
    · have _ := h_eq
      dsimp only [Menu.ledger, markedFill]
      simp only [Sum.elim_inl]
      cases a₀ p with
      | none => rfl
      | some z' =>
        dsimp only [Option.elim_some]
        split_ifs
        · exact asks_natAdd A e a' _
        · rfl
    · exact False.elim (h_eq rfl)
  have hq_le : ∀ a ∈ U_fill, ∀ b' ∈ R₀.slots a, ∀ i, q_fill a b' i ≤ (Cf).N := by
    intro a ha_mem b' hb' i
    rcases Finset.mem_image.mp ha_mem with ⟨z, _, rfl⟩
    rcases Finset.mem_image.mp hb' with ⟨a', _, rfl⟩
    exact (marked_order_le A e a' i).trans (le_max_left N₀ 1)
  have hN : 1 ≤ (Cf).N := le_max_right N₀ 1
  have hwide := Half.wide_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    p k m x s hΔ hx hH ρ hnoise j
  have hp := Half.prior_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    x D₁ H F s j P k m hx hD hH htop hf r₀
  have he := program_sweep (v := m.v) (B := B₁) (top := D₁ + G * H + H)
    W₀ R₀ (Cf).N (F s).c Φ₀ (Half.blank_typed p u₀ (F s)) ((F s).T j) W
    (Half.level p u₀ x D₁ (H / 2)) endpoints (F s).ω (Half.lanes p u₀)
    (laneBase (m := fun _ : Fin G => r₄) p u₀ D₁ x.step) h₀ G₀
    U_fill l_fill q_fill M Q ℓ₀ (fun i => (F i).S j) ρ (Half.active_typed p u₀ x D₁ F s hc)
    ((F s).program x D₁ 0 0 0).spare hb hw hmass hblank hleft hl hi
    (Half.blank_basis p u₀ x (F s) D₁) (Half.anti p u₀) (Half.lane_range p u₀ x hx hH hD)
    (by intro g i; rw [Half.level_lanes]; unfold mid; rw [hr₀])
    (by intro g i; dsimp only [endpoints, step]; rw [Half.level_lanes]; unfold mid; rw [hr₀]; exact (add_assoc _ _ _).symm)
    hN (add_nonneg (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hH)) hH)
    hmax hsnd hn (fun i => add_le_add_right (le_add_of_nonneg_right hu₀.1) _)
    (Half.level_anti p u₀ x hx _ _) hk hU h0 hor.inj hor.unram hor.split hd hor.fresh hor.prime
    hM hB (fun i r' τ z => hu i τ r' z) hpr hq_le hk₀
    (le_max_left 1 _) (le_max_right _ _) (shiftR (Cf).r Δ₀) S₀
    (shiftR_pos (Cf).r (Cf).pos Δ₀) (Half.scales_pos p _ (Cf) _)
    T.perm T.z T.value T.size_le (hwide · ·)
    (fun κ hκ L u => ⟨(hp κ hκ L u).1, (hp κ hκ L u).2, by rw [hr₀]; exact ha κ hκ L u⟩)
  dsimp only [W₀, Φ₀, ℓ₀, G₀] at he
  rw [hr₀, Half.blank_cost] at he
  dsimp only [h₀] at he
  simp_rw [Half.sameProgram p u₀ x D₁ H F s hc M Q] at he
  have hjet : ∀ i : σ, jetRate R₀ (Cf).N U_fill l_fill q_fill M i =
      physicalJet A.m q₀ N₀ e (M i) :=
    active_jet_fill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr a₀ s M
  simp_rw [hjet] at he
  have hcard : 0 < (Fintype.card (OtherWords (m := fun _ : Fin G => r₄) p u₀) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_word : (Fintype.card (Word (Half.width p r₂)) : ℝ) =
      (Fintype.card (OtherWords (m := fun _ : Fin G => r₄) p u₀) : ℝ) * ((r₂ : ℕ) : ℝ) := by
    have heq := Fintype.card_congr (Half.lanes p u₀)
    rw [Fintype.card_prod, Fintype.card_fin] at heq
    rw [← heq, Nat.cast_mul]
  have horig : (∑ w', original R₀ (shiftR (Cf).r Δ₀) S₀ (k j) w') /
      (Fintype.card (OtherWords (m := fun _ : Fin G => r₄) p u₀) : ℝ) =
      ((r₂ : ℕ) : ℝ) * (Cf).offset p (k j) + ((r₂ : ℕ) : ℝ) * Δ₀ := by
    have hsum : (∑ w', original R₀ (shiftR (Cf).r Δ₀) S₀ (k j) w') =
        (∑ w', original R₀ (Cf).r S₀ (k j) w') +
          (Fintype.card (OtherWords (m := fun _ : Fin G => r₄) p u₀) : ℝ) * (((r₂ : ℕ) : ℝ) * Δ₀) := by
      have hpt : ∀ w', original R₀ (shiftR (Cf).r Δ₀) S₀ (k j) w' =
          original R₀ (Cf).r S₀ (k j) w' + Δ₀ := fun w' =>
        original_shiftR R₀ (Cf).r (Cf).pos Δ₀ S₀ (Half.scales_pos p _ (Cf) _) (k j) w'
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcard_word, mul_assoc]
    rw [hsum, add_div, mul_div_cancel_left₀ _ hcard.ne',
      Half.bill p u₀ (fun i => Fin.natAdd r₂ i) (Cf) a₀ (k j)]
    simp only [markedFill_blank_weight, Finset.sum_const_zero,
      Finset.expect_const Finset.univ_nonempty, add_zero]
  rw [horig] at he
  have hcenter : ∀ i, (((F i).program x D₁ (M i) (Q i) (evenDepth r₂ H)).center ((F i).S j)) =
      (((F i).program x D₁ 0 0 (evenDepth r₂ H)).center ((F i).S j)) := fun _ => rfl
  simp_rw [hcenter] at he
  unfold Split.frontPay Split.rearPay Split.leftMid Split.scale innerPoint
  simp_rw [fun i => (hc i).tests, fun i => (hc i).mass]
  dsimp only [step] at he ⊢
  linarith only [he]

end FillCore

/-! ## Section 6: `Trial.BlocksShift` and Polar Selection with Shifted `r` -/

section PolarFillSelect
variable {b : ℕ}

variable {E J σ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J]
  [IsGalois ℚ E] {X Z M G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
  {V U : J → Actual E} {fee : J → ℝ} {D : ∀ i, LeafData hζ t X Z (V i) (fee i)}
  (A : Arrangement hζ V U fee D) {n : ℕ}
  (e : Fin (Fintype.card (GraphIndex J (Coordinates n J) ⊕ Coordinates n J)) ≃
    (GraphIndex J (Coordinates n J) ⊕ Coordinates n J))

set_option quotPrecheck false
local notation "C₀" => Coordinates n J
local notation "I₀" => GraphIndex J (Coordinates n J)
local notation "rk" => Fintype.card (I₀ ⊕ C₀)
local notation "r₂" => (rk + rk)
local notation "r₄" => (r₂ + r₂)
local notation "N₀" => Fintype.card (Parts X Z)
local notation "q₀" => fun τ x => graphOrder (N := C₀) (fun j => A.orders j τ x)
local notation "slots₀" => Gal(E/ℚ) × ↥A.m.s
local notation "b₀" => fun j => (packet hζ 1 t (V j)).B / (Module.finrank ℚ E : ℝ)

variable (D₀ : ℝ) (J₀ : Grid G σ t) {f₁ : ℕ}
  (shift_fill : Fin G × Fin f₁ → ℕ)
  (band_fill : Fin G × Fin f₁ → Band)
  (τ_fill : Fin G × Fin f₁ → Gal(E/ℚ))
  (hbound : ∀ x, band_fill x ≤ J₀.cover)
  (hsep : (Set.univ : Set (β_fill G σ f₁)).Pairwise fun k l =>
    Disjoint ((Sum.elim J₀.band band_fill k : Band) : Set ℝ)
      ((Sum.elim J₀.band band_fill l : Band) : Set ℝ))
  (r : (E →+* ℂ) → ℝ) (hr : ∀ τ, 0 < r τ)

local notation "C" => marked A e D₀ J₀ r hr
local notation "Cf" => markedFill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
local notation "sz" => fun τ => jointSizes (baseSizes E C₀ b₀ τ ∘ e) (Real.exp (-D₀))

namespace Trial

/-- Construct `Half.DigitsShift` directly from `Trial.BlocksShift` at candidate `s`. -/
def digits_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {p : Fin G} {u₀ : Fin r₄}
    (x : State E σ G r₄) (P : History G σ → Packets E Λ G r₄ b) (k : Λ → ℕ)
    {B₁ top cap Δ₀ : ℝ} (m : SweepScale (Cf) k B₁ top cap)
    (hΔ : 0 ≤ Δ₀)
    (R : ∀ i : σ, RawPacketShift (Cf) k P m (x.basal p i).history Δ₀)
    (V₁ : ∀ i : σ, BlocksShift p u₀ A₁ A₂ (R i)) (s : σ) :
    Half.DigitsShift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr p u₀ x
      (fun i => (V₁ i).split hΔ) s Δ₀ := by
  let d := Half.lanes p u₀
  let box := fun a : OtherWords (m := fun _ : Fin G => r₄) p u₀ × Fin r₂ =>
    (R s).X (twinIndex p u₀ (a.1, .inr a.2))
  let E_iso := Equiv.piCongrLeft box d.symm
  let z_map := fun (u : Fin b) (w : Word (Half.width p r₂)) =>
    (R s).z u (twinIndex p u₀ ((d.symm w).1, .inr (d.symm w).2))
  let V' : ∀ i : σ, Erdos137.Calibration.Edge.Trial.Blocks p u₀ A₁ A₂ ((R i).toRaw hΔ) :=
    fun i => (V₁ i).toBlocks hΔ
  refine Half.digits_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    x (fun i => (V₁ i).split hΔ) s (Split.neighbors (fun i => (V' i).split) s) k
    m (Split.neighbors_at (fun i => (V' i).split) s x s)
    ((R s).regroup hΔ (Erdos137.Calibration.Edge.Trial.congruent V' s s).some (by
      intro l
      rw [Split.neighbors_at]
      exact RowProgram.paired_pure _ _ ((V' s).pure l).1 ((V' s).pure l).2))
    (fun w => box (d.symm w)) ((V₁ s).right.trans E_iso.symm) z_map ?_
  intro u w y
  have h := Half.repack_datum p u₀ (((V' s).split).g u) (d.symm w)
  change datum (m := Half.width p r₂) _ (d (d.symm w)) = _ at h
  rw [Equiv.apply_symm_apply] at h
  change datum (m := Half.width p r₂) (Half.repack p u₀ ((V' s).split.g u)) w y = _
  rw [h]
  change ((V' s).split.g u) (Pi.single (d.symm w) 1) y =
    (R s).z u _ (E_iso.symm ((V₁ s).right y) w)
  have hsingle := Erdos137.Calibration.Edge.Trial.single ((V' s).blank u) (d.symm w) y
  change ((V' s).split.g u) (Pi.single (d.symm w) 1) y = _ at hsingle
  rw [hsingle]
  have he : (V₁ s).right y (d.symm w) = E_iso.symm ((V₁ s).right y) w := by
    have hh := Equiv.piCongrLeft_apply_apply box d.symm (E_iso.symm ((V₁ s).right y)) w
    change E_iso (E_iso.symm ((V₁ s).right y)) (d.symm w) = _ at hh
    rw [Equiv.apply_symm_apply] at hh
    exact hh
  change (R s).z u _ ((V₁ s).right y (d.symm w)) = _
  rw [he]

end Trial

set_option maxHeartbeats 2400000 in
/-- Shifted-`r` version of `Split.swept` for `markedFill` with `overhead E + Δ₀`. -/
theorem split_swept_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {B H δ a : ℝ} {p : Fin G} {u₀ : Fin r₄}
    (s : σ) (F : σ → Split E Λ A₁ A₂ b p u₀)
    (P : History G σ → Packets E Λ G r₄ b) (W : WindowPrice.System E)
    (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    {top cap Δ₀ : ℝ} (m : SweepScale (Cf) k B top cap)
    (L : σ → Factor E r₂) (hΔ : 0 ≤ Δ₀)
    (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x) (hf : ∀ i, P (x.basal p i).history = (F i).packets)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : Real.exp (3 * a ^ 3) ≤ B)
    (hb : 0 < b) (hw : ∀ i, 0 < (F i).ω)
    (hL : ∀ i, IsUnit (L i))
    (hboundL : ∀ i (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L i j l : E)‖ ≤ Real.exp (a ^ 2))
    (hD₀ : |D₀| ≤ a ^ 2) (hbase : ∀ j, |(b₀) j| ≤ a ^ 2)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val : ℝ) ∈ Set.Icc (Real.exp (a ^ 3)) (Real.exp (2 * a ^ 3)))
    (hc : ∀ i, (F i).Shared (F s)) (hmass : ∀ u, ((F s).c u).J.mass = (F s).ω)
    (hv : (2 * B) ^ (3 ^ r₄ * Module.finrank ℚ E) < m.v.resPrime.val)
    (hdisc : m.v.abv (discr E) = 1)
    (hshort : (Cf).R.envelope.hi ≤ m.v.resPrime.val * (Cf).R.envelope.lo)
    (hblank : ∀ j, ((F s).T j).Pure) (hleft : ∀ i j, ((F i).S j).Pure)
    (hor : ∀ j, Half.Orbit m.v ρ (k j)) (hk : ∀ j, (k j).Coprime m.v.resPrime.val)
    (hk₀ : ∀ j, 0 < k j)
    (htop : D₁ + G * H + H ≤ top)
    (r₀ : RawPacketShift (Cf) k P m (x.basal p s).history Δ₀)
    (T : Half.DigitsShift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr p u₀ x F s Δ₀)
    (hnoise : Half.noise m.v ρ (Cf).N ≤ m.noise)
    (ha' : ∀ j, Half.ActiveReads p u₀ x D₁ H F s (Cf) m.v
      (Finset.univ.image (fun z => Sum.inl (p, z)))
      (fun u => match u with | .inl (_, z) => z | .inr _ => s)
      (fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0) j)
    (ξ : ℝ) (he : (Fintype.card σ : ℝ)⁻¹ * (H / 2) * ((r₂ : ℕ) : ℝ) * (overhead E + Δ₀) ≤ ξ)
    (ht : ((r₂ : ℕ) : ℝ) * (H * (Module.finrank ℚ E * δ)) ≤ ξ / 2) :
    let g := fun i l => rowRate (L i) sz ((Cf).offset p (k l))
    let jets := fun i (_ : Λ) => physicalJet A.m q₀ N₀ e (L i)
    let y := (F s).rightPay W x D₁
    let B₀ := fun l => ((r₂ : ℕ) : ℝ) * (Cf).offset p (k l)
    let u₁ := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
    (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
      (H / 2) * (B₀ l - rk * (Module.finrank ℚ E : ℝ) * D₀)| ≤ ξ / 2) →
    (∀ l, |y (H / 2 + u₁) l - y 0 l - (H / 2 + u₁) * B₀ l| ≤ ξ / 2) →
    (∀ l, |y H l - y 0 l - H * B₀ l| ≤ ξ) →
    Nonempty (PairData g jets (fun i => (F i).gain W x D₁ H (L i) (innerPoint r₂ H))
      (Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0) H ξ) := by
  intro g jets y B₀ u₁ hm hy hrise
  have hQ : ∀ i : σ, ∃ Q : Factor E r₂, Q.IsLowerTriangular ∧
      (∀ r', Q r' r' = (ρ (i, r')).resPrime.val) ∧ Q.det ≠ 0 ∧
      (∀ (τ : E →ₐ[ℚ] ℂ) r' z, ‖τ ((Q * L i) r' z : E)‖ ≤ Real.exp (3 * a ^ 3)) ∧
      Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0 (fun l =>
        (F i).rearPay W x D₁ H (L i) Q l -
          ((F i).leftPay W x D₁ l + (F i).rightPay W x D₁ 0 l) -
          rearBill H (innerPoint r₂ H) (g i l) (residueRate ρ i) -
          ((r₂ : ℕ) : ℝ) * (H * (Module.finrank ℚ E * δ))) := by
    intro i
    obtain ⟨Q, htri, hdiag, hdet, hboundQ, hext⟩ :=
      (F i).rear_marked_fill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr P W k x D₁ i
        (L i) hδ ha hx (hf i) hD hH hB hb (hw i) (hL i) (hboundL i) hD₀ hbase
        (fun r' => (ρ (i, r')).resPrime.val) (fun r' => hq (i, r'))
    refine ⟨Q, htri, hdiag, hdet, hboundQ, ?_⟩
    have hlb : ∀ l, ((F i).program x D₁ (L i) Q (evenDepth r₂ H)).leftBase ((F i).S l) =
        ((F i).program x D₁ 0 0 0).leftBase ((F i).S l) := fun _ => rfl
    have hyt : ∀ l, ((F i).program x D₁ (L i) Q (evenDepth r₂ H)).yTest ((F i).T l) 0 =
        ((F i).program x D₁ 0 0 0).yTest ((F i).T l) 0 := fun _ => rfl
    have hrr : residueRate ρ i =
        fun j => (Module.finrank ℚ E : ℝ) * Real.log ↑(ρ (i, j)).resPrime.val := rfl
    simp_rw [hlb, hyt] at hext
    rw [hrr]
    simpa only [Split.rearPay, Split.leftPay, Split.rightPay, g, ← Nat.cast_add rk rk] using hext
  choose Q hQ_tri hQ_diag hQ_det hQ_bound hQ_ext using hQ
  have hB₀ : 1 ≤ B := (Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg ha.1 3))).trans hB
  refine Split.paired W x D₁ H F s L Q g (fun i _ => physicalJet A.m q₀ N₀ e (L i))
    (residueRate ρ) B₀ (Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0)
    u₁ (u₁ * ((r₂ : ℕ) : ℝ) * (overhead E + Δ₀)) (((r₂ : ℕ) : ℝ) * (H * (Module.finrank ℚ E * δ))) ξ
    hc he ht ?_ ?_ hy hrise hQ_ext
  · intro l
    exact half_core_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
      x D₁ H F s P k m ρ l L Q W hΔ hx hD hH hB₀ hv hdisc hshort htop hb (hw s) hmass hc
      (hblank l) (fun i => hleft i l) hL hQ_tri hQ_det hQ_diag
      (fun i τ r' z => (hQ_bound i τ r' z).trans hB) (hor l) (hk l) (hk₀ l)
      (hf s) r₀ T hnoise (ha' l)
  · intro i l
    change |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
        (H / 2) * ∑ r', (rowRate (L i) sz ((Cf).offset p (k l)) r' -
          physicalJet A.m q₀ N₀ e (L i) r')| ≤ ξ / 2
    rw [rate_total A e (L i) (hL i) D₀ ((Cf).offset p (k l))]
    exact hm i l

set_option maxHeartbeats 2400000 in
/-- Polar selection for shifted-`r` `markedFill` given a `Valid` state `(p, x)` and an extension
bound `hExt` (matching `Trial.joint`'s conclusion cleanly). -/
theorem polar_select_fill_shift {Y₁ Y₂ Λ : Type} [Fintype Y₁] [Fintype Y₂]
    [Nonempty Y₁] [Nonempty Y₂] [Fintype Λ] [Nonempty Λ] [Profiles]
    [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {B H δ a : ℝ} {p : Fin G} {u₀ : Fin r₄}
    (P : History G σ → Packets E Λ G r₄ b) (W : WindowPrice.System E)
    (k : Λ → ℕ) (x : State E σ G r₄) (D₁ : ℝ)
    {top cap Δ₀ : ℝ} (m : SweepScale (Cf) k B top cap)
    (R : ∀ i : σ, RawPacketShift (Cf) k P m (x.basal p i).history Δ₀)
    (V₁ : ∀ i : σ, Erdos137.Calibration.Edge.Trial.BlocksShift p u₀ A₁ A₂ (R i)) (s : σ)
    (hΔ : 0 ≤ Δ₀)
    (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hx : Valid B H p.val x)
    (hD : 0 ≤ D₁) (hH : 0 ≤ H) (hB : Real.exp (3 * a ^ 3) ≤ B)
    (hlarge : Real.exp (a ^ 2) ≤ B)
    (hb : 0 < b) (hw : ∀ i, 0 < (P (x.basal p i).history).ω)
    (hD₀ : |D₀| ≤ a ^ 2) (hbase : ∀ j, |(b₀) j| ≤ a ^ 2)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val : ℝ) ∈ Set.Icc (Real.exp (a ^ 3)) (Real.exp (2 * a ^ 3)))
    (hv : (2 * B) ^ (3 ^ r₄ * Module.finrank ℚ E) < m.v.resPrime.val)
    (hdisc : m.v.abv (discr E) = 1)
    (hshort : (Cf).R.envelope.hi ≤ m.v.resPrime.val * (Cf).R.envelope.lo)
    (hor : ∀ j, Half.Orbit m.v ρ (k j)) (hk : ∀ j, (k j).Coprime m.v.resPrime.val)
    (hk₀ : ∀ j, 0 < k j)
    (htop : D₁ + G * H + H ≤ top)
    (hnoise : Half.noise m.v ρ (Cf).N ≤ m.noise)
    (hc_eq : ∀ i, (P (x.basal p i).history).c = (P (x.basal p s).history).c)
    (hblank_eq : ∀ i u d y, (V₁ i).blank u d y = (V₁ s).blank u d y)
    (hT_eq : ∀ i, (V₁ i).T = (V₁ s).T)
    (ξ : ℝ) (he : (Fintype.card σ : ℝ)⁻¹ * (H / 2) * ((r₂ : ℕ) : ℝ) * (overhead E + Δ₀) ≤ ξ)
    (ht : ((r₂ : ℕ) : ℝ) * (H * (Module.finrank ℚ E * δ)) ≤ ξ / 2)
    (hξ : 0 ≤ ξ)
    (hExt : ∀ Δ, Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0 Δ →
      (𝔼 l, Δ l) ≤ ξ / 2) :
    let F := fun i => (V₁ i).split hΔ
    let y := (F s).rightPay W x D₁
    let B₀ := fun l => ((r₂ : ℕ) : ℝ) * (Cf).offset p (k l)
    let u₁ := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
    (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
      (H / 2) * (B₀ l - rk * (Module.finrank ℚ E : ℝ) * D₀)| ≤ ξ / 2) →
    (∀ l, |y (H / 2 + u₁) l - y 0 l - (H / 2 + u₁) * B₀ l| ≤ ξ / 2) →
    (∀ l, |y H l - y 0 l - H * B₀ l| ≤ ξ) →
    ∃ i : σ, ∀ L : Factor E r₂,
      IsUnit L ∧ (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l : E)‖ ≤ Real.exp (a ^ 2)) →
      ∀ h ∈ orderedBox r₂ H,
      |(𝔼 l, mainBill h (rowRate L sz ((Cf).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) -
        (𝔼 l, (F i).gain W x D₁ H L h l)| ≤ 2 * ((r₂ : ℕ) + 2 : ℝ) * (6 * ξ) := by
  intro F y B₀ u₁ hm hy hrise
  let V' : ∀ i : σ, Erdos137.Calibration.Edge.Trial.Blocks p u₀ A₁ A₂ ((R i).toRaw hΔ) :=
    fun i => (V₁ i).toBlocks hΔ
  have hshared : ∀ i, (F i).Shared (F s) :=
    Erdos137.Calibration.Edge.Trial.shared V' s hc_eq hblank_eq hT_eq
  have ha' : ∀ j, Half.ActiveReads p u₀ x D₁ H F s (Cf) m.v
      (Finset.univ.image (fun z => Sum.inl (p, z)))
      (fun u => match u with | .inl (_, z) => z | .inr _ => s)
      (fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0) j := by
    have hact := Erdos137.Calibration.Edge.Trial.active V' s hx hD hH htop hc_eq
      (Finset.univ.image (fun z => Sum.inl (p, z)))
      (fun u => match u with | .inl (_, z) => z | .inr _ => s)
      (fun _ a idx => match a with | .inl a' => meshOrder A.m q₀ e a' idx | .inr _ => 0)
      (by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨z, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(p, z), J₀.full p z, rfl⟩))
      (by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨z, _, rfl⟩
        rfl)
      (by
        intro u hu d hd i'
        rcases Finset.mem_image.mp hu with ⟨z, _, rfl⟩
        rcases d with d' | ⟨⟩
        · simp only [Menu.withR, markedFill, ↓reduceIte]
          exact asks_castAdd A e d' i'
        · exfalso
          change Sum.inr _ ∈ (Finset.univ : Finset slots₀).image Sum.inl at hd
          rcases Finset.mem_image.mp hd with ⟨_, _, h_abs⟩
          cases h_abs)
    exact hact
  have hT_digits := Erdos137.Calibration.Edge.Trial.digits_fill_shift A e D₀ J₀
    shift_fill band_fill τ_fill hbound hsep r hr x P k m hΔ R V₁ s
  have : Nonempty (OtherWords (m := fun _ : Fin G => r₄) p u₀) := ⟨⟨fun _ => u₀, rfl⟩⟩
  let allow : σ → Factor E r₂ → Prop := fun _ L =>
    IsUnit L ∧ (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l : E)‖ ≤ Real.exp (a ^ 2))
  let g : σ → Factor E r₂ → Λ → Fin r₂ → ℝ := fun _ L l => rowRate L sz ((Cf).offset p (k l))
  let J : σ → Factor E r₂ → Λ → Fin r₂ → ℝ := fun _ L _ => physicalJet A.m q₀ N₀ e L
  let I : σ → Factor E r₂ → Λ → (Fin r₂ → ℝ) → ℝ := fun i L l h => (F i).gain W x D₁ H L h l
  have hB1 : 1 ≤ B := (Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg ha.1 3))).trans hB
  let P_nb := Split.neighbors F s
  let R_s_nb : RawPacketShift (Cf) k P_nb m (x.basal p s).history Δ₀ :=
    (R s).regroup hΔ (Erdos137.Calibration.Edge.Trial.congruent V' s s).some (by
      intro l
      dsimp only [P_nb]
      rw [Split.neighbors_at]
      exact RowProgram.paired_pure _ _ ((V' s).pure l).1 ((V' s).pure l).2)
  refine reflected_selection allow g J I hH hξ ?_ ?_ ?_
  · intro i L _ l
    have hscale_pos : 0 < (F i).scale :=
      mul_pos (mul_pos (Nat.cast_pos.mpr hb) (hw i)) (Nat.cast_pos.mpr Fintype.card_pos)
    exact ((F i).program x D₁ L 0 (evenDepth r₂ H)).x_concave ((F i).S l) W
      (g i L l) (J i L l) hscale_pos ((F i).leftPay W x D₁ l) H
  · intro i L hallow h hh
    have hleg : Legal B H L h :=
      ⟨hallow.1, fun i' τ j' => (hallow.2 τ i' j').trans hlarge, hh⟩
    have hf_ext := (F i).forward_marked_fill A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
      P_nb W k x D₁ L 0 h hx (Split.neighbors_at F s x i) hleg hB1 hH hb (hw i)
    have hlb : ∀ l, ((F i).program x D₁ L 0 (evenDepth r₂ H)).leftBase ((F i).S l) =
        ((F i).program x D₁ 0 0 0).leftBase ((F i).S l) := fun _ => rfl
    simp_rw [hlb, sub_div] at hf_ext
    have hub := hExt _ (Erdos137.Calibration.Edge.local_extension W
      (Erdos137.Calibration.Edge.Trial.congruent V' s) hf_ext)
    change (𝔼 l, (I i L l h - mainBill h (g i L l) (J i L l))) ≤ ξ / 2 at hub
    rw [expect_sub_distrib] at hub
    linarith only [hub, hξ]
  · intro L hL_all
    let pd := (split_swept_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr s
      F P_nb W k x D₁ m L hΔ hδ ha hx (Split.neighbors_at F s x) hD hH hB hb hw
      (fun i => (hL_all i).1) (fun i => (hL_all i).2) hD₀ hbase ρ hq hshared ((R s).mass)
      hv hdisc hshort (fun j => ((V' s).pure j).2) (fun i j => ((V' i).pure j).1) hor hk hk₀
      htop R_s_nb hT_digits hnoise ha' ξ he ht hm hy hrise).some
    refine ⟨({ pd with
      extension := fun i =>
        Erdos137.Calibration.Edge.local_extension W
          (Erdos137.Calibration.Edge.Trial.congruent V' s) (pd.extension i) } :
      PairData _ _ _ (Extension (child B H) State.step ((Cf).rates k) (pay P W) D₁ p.val x 0)
        H ξ).reflect hExt⟩

section PolarGlobalSelect

attribute [local instance] Erdos137.Calibration.pageFintype

/-- End-to-end polar selection over `globalPackets_select_shift` with `markedFill` and
`overhead E + Δ₀`, yielding `Valid` `(p, x)` and matching `Trial.joint`'s conclusion. -/
theorem polar_select_global_fill_shift {Y₁ Y₂ Λ ι₀ P_p Z : Type}
    [Fintype Y₁] [Fintype Y₂] [Nonempty Y₁] [Nonempty Y₂]
    [Fintype Λ] [Nonempty Λ] [Profiles]
    [Fintype σ] [Nonempty σ] [NeZero r₂] [NeZero b]
    [Fintype ι₀] [Fintype Z]
    {A₁ : Env Y₁} {A₂ : Env Y₂} {u₀ : Fin r₄}
    {S₀ : ι₀ → Sector} {t_top e_t H₀ : ℝ} {p₀ : PUnit.{1} → P_p → Fin b → ι₀}
    {weight : P_p → ℝ} {I_sec : P_p → Fin b → Sector}
    {d_tr : ℕ} {T_tr : Finset P_p} {J_tr : Sector}
    (init₀ : (Fin G → Fin r₄) → Tape E ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin r₄ → List (Pass E ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin r₄) → Factory E Z PUnit.{1} b e_t (fun _ => H₀) weight I_sec d_tr T_tr J_tr)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I_sec l i)
    (c : Fin b → Cut) (hc : ∀ u, J_tr ≤ (c u).J)
    (k : Λ → ℕ) (top ω base0 : ℝ) (W : WindowPrice.System E)
    {B H D₁ cap Δ₀ η ε ζ ϵ δ a : ℝ} {g : ℕ}
    (s : σ)
    (hΔ : 0 ≤ Δ₀)
    (m : SweepScale (Cf) k B top cap)
    (data : ∀ i ≤ G, ∀ a' : History G σ, (∀ q, a' q = none ↔ i ≤ q.val) →
      RawPacketShift (Cf) k (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0) m a' Δ₀)
    (ht₀ : 0 ≤ t_top) (hω : 0 < ω) (hϵ : 0 ≤ ϵ) (hζ : 0 ≤ ζ)
    (hu : top ≤ levelTop H₀ d_tr)
    (hv_lvl : ∀ l ∈ T_tr, ∀ k', weight l = 1 / (2 : ℝ) ^ k' → levelTop H₀ k' ≤ t_top)
    (hcop : ∀ p' s' i l', passes p' s' i = [] ∨ legal (passes p' s' i) (k l'))
    (hstep : ∀ p' a', Filled p'.val a' → ∀ s' i, passes p' s' i = [] ∨
      ∑ w : OtherWords (m := fun _ : Fin G => r₄) p' ⟨0, NeZero.pos r₄⟩,
        total (F₀ (sliceWord p' ⟨0, NeZero.pos r₄⟩ i w))
          (coordTape init₀ passes a' (sliceWord p' ⟨0, NeZero.pos r₄⟩ i w)) (passes p' s' i) ≤
      ϵ * pageScale (m := fun _ : Fin G => r₄) p' ⟨0, NeZero.pos r₄⟩ b ω)
    (initial : ∀ l, -ζ ≤ Packets.error W
      (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 (fun _ => none)) l ((Cf).slope (k l)) (top / 2))
    (ends : ∀ i ≤ G, ∀ a' : History G σ, Filled i a' → ∀ l,
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a') l ((Cf).slope (k l)) 0 ≤ ε ∧
      Packets.error W (globalPackets init₀ passes F₀ hs₀ c hc k top ω base0 a') l ((Cf).slope (k l)) top ≤ ε)
    (hH_pos : 0 < H) (hg : 1 ≤ (g : ℝ)) (hG : G = g ^ 8)
    (hcap : (G : ℝ) * H ≤ cap) (hcap' : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ cap)
    (hD_lvl : 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ D₁) (ht_top : D₁ + G * H + 2 * H * ((g : ℝ) ^ 2) ^ 3 ≤ top)
    (hgap : 2 * remainder H ((g : ℝ) ^ 2) cap (overhead E + Δ₀) 0 (ε + 2 * (ζ + G * ϵ)) < (G : ℝ) * η)
    (hδ : 0 < δ) (ha : Split.Wide E r₂ δ a)
    (hB : Real.exp (3 * a ^ 3) ≤ B) (hlarge : Real.exp (a ^ 2) ≤ B)
    (hb : 0 < b)
    (hD₀ : |D₀| ≤ a ^ 2) (hbase : ∀ j, |(b₀) j| ≤ a ^ 2)
    (ρ : σ × Fin r₂ → FinPlace E)
    (hq : ∀ i, ((ρ i).resPrime.val : ℝ) ∈ Set.Icc (Real.exp (a ^ 3)) (Real.exp (2 * a ^ 3)))
    (hv : (2 * B) ^ (3 ^ r₄ * Module.finrank ℚ E) < m.v.resPrime.val)
    (hdisc : m.v.abv (discr E) = 1)
    (hshort : (Cf).R.envelope.hi ≤ m.v.resPrime.val * (Cf).R.envelope.lo)
    (hor : ∀ j, Half.Orbit m.v ρ (k j)) (hk : ∀ j, (k j).Coprime m.v.resPrime.val)
    (hk₀ : ∀ j, 0 < k j)
    (hnoise : Half.noise m.v ρ (Cf).N ≤ m.noise)
    (ξ : ℝ) (he : (Fintype.card σ : ℝ)⁻¹ * (H / 2) * ((r₂ : ℕ) : ℝ) * (overhead E + Δ₀) ≤ ξ)
    (ht : ((r₂ : ℕ) : ℝ) * (H * (Module.finrank ℚ E * δ)) ≤ ξ / 2)
    (hξ : 0 ≤ ξ) (hsmall : ((r₄ : ℕ) : ℝ) * (η + ϵ) ≤ ξ / 2) :
    let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
    ∃ (p : Fin G) (x : State E σ G r₄), Valid B H p.val x ∧
      ∀ (R : ∀ i : σ, RawPacketShift (Cf) k P_fn m (x.basal p i).history Δ₀)
        (V₁ : ∀ i : σ, Erdos137.Calibration.Edge.Trial.BlocksShift p u₀ A₁ A₂ (R i)),
      (∀ i u d y, (V₁ i).blank u d y = (V₁ s).blank u d y) →
      (∀ i, (V₁ i).T = (V₁ s).T) →
      let F := fun i => (V₁ i).split hΔ
      let y := (F s).rightPay W x D₁
      let B₀ := fun l => ((r₂ : ℕ) : ℝ) * (Cf).offset p (k l)
      let u₁ := (Fintype.card σ : ℝ)⁻¹ * (H / 2)
      (∀ i l, |(F i).leftMid W x D₁ H l - (F i).leftPay W x D₁ l -
        (H / 2) * (B₀ l - rk * (Module.finrank ℚ E : ℝ) * D₀)| ≤ ξ / 2) →
      (∀ l, |y (H / 2 + u₁) l - y 0 l - (H / 2 + u₁) * B₀ l| ≤ ξ / 2) →
      (∀ l, |y H l - y 0 l - H * B₀ l| ≤ ξ) →
      ∃ i : σ, ∀ L : Factor E r₂,
        IsUnit L ∧ (∀ (τ : E →ₐ[ℚ] ℂ) j l, ‖τ (L j l : E)‖ ≤ Real.exp (a ^ 2)) →
        ∀ h ∈ orderedBox r₂ H,
        |(𝔼 l, mainBill h (rowRate L sz ((Cf).offset p (k l))) (physicalJet A.m q₀ N₀ e L)) -
          (𝔼 l, (F i).gain W x D₁ H L h l)| ≤ 2 * ((r₂ : ℕ) + 2 : ℝ) * (6 * ξ) := by
  let P_fn := globalPackets init₀ passes F₀ hs₀ c hc k top ω base0
  obtain ⟨p, x, hx, hExt⟩ := globalPackets_select_shift (Cf) init₀ passes F₀ hs₀ c hc k top ω base0 W
    hΔ m data ht₀ hω hϵ hζ hu hv_lvl hcop hstep initial ends hH_pos hg hG hcap hcap' hD_lvl ht_top hgap
  refine ⟨p, x, hx, fun R V₁ hblank_eq hT_eq => ?_⟩
  have hExt0 : ∀ Δ, Extension (child B H) State.step ((Cf).rates k) (pay P_fn W) D₁ p.val x 0 Δ →
      (𝔼 l, Δ l) ≤ ξ / 2 := fun Δ hext => by
    have h0 := hExt 0 Δ hext
    rw [add_zero] at h0
    exact h0.trans hsmall
  have hD_nonneg : 0 ≤ D₁ := le_trans (by positivity) hD_lvl
  have htop_le : D₁ + G * H + H ≤ top := by
    have hg2 : H ≤ 2 * H * ((g : ℝ) ^ 2) ^ 3 := by
      have hg_sq : (1 : ℝ) ≤ (g : ℝ) ^ 2 := one_le_pow₀ hg
      have hg_cube : (1 : ℝ) ≤ ((g : ℝ) ^ 2) ^ 3 := one_le_pow₀ hg_sq
      have h1 : (1 : ℝ) ≤ 2 * ((g : ℝ) ^ 2) ^ 3 := by linarith
      nlinarith [hH_pos, h1]
    linarith only [ht_top, hg2]
  exact polar_select_fill_shift A e D₀ J₀ shift_fill band_fill τ_fill hbound hsep r hr
    P_fn W k x D₁ m R V₁ s hΔ hδ ha hx hD_nonneg hH_pos.le hB hlarge hb
    (fun _ => hω) hD₀ hbase ρ hq hv hdisc hshort hor hk hk₀ htop_le hnoise
    (fun _ => rfl) hblank_eq hT_eq ξ he ht hξ hExt0

end PolarGlobalSelect

end PolarFillSelect

end

end Erdos137.Calibration.Edge
