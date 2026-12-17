import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalCloseQuant
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpTensorEventual
import UpTensorVaryingClip
import UpTensorPacked
import UpChebSweepChoose
import UpChebSweepSound
import UpReserveBound
import UpPolarSimplex
import OAI.NumberTheory.Beal.Degree.Segre

set_option autoImplicit false

namespace Erdos137.FinalPlan

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlanBox Erdos137.FinalClose Erdos137.FinalStage
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative
open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Erdos137.Relative.Joint.allProfiles
attribute [local instance] Erdos137.Calibration.pageFintype

private theorem joint_bose : Bose := by
  have := Cone.costs
  exact bose

private theorem joint_segre : Degree.SegreTheory := by
  have := Cone.costs
  exact Degree.segreTheory

attribute [local instance] joint_bose joint_segre


/-! ## Section 2: `TapeSameData` and `Trial.BlocksShift` Construction -/

section TapeSame

structure PassSameData {K ι Q P : Type} [Field K] [NumberField K] {n : ℕ}
    {p : Q → P → Fin n → ι} {t_top : ℝ} (a₁ a₂ : Pass K ι p t_top) : Prop where
  hv : a₁.v = a₂.v
  hix : a₁.ix = a₂.ix
  hs : HEq a₁.s a₂.s

structure TapeSameData {K ι : Type} [Field K] [NumberField K] {S : ι → Sector} {t_top : ℝ}
    (u₁ u₂ : Tape K ι S t_top) : Prop where
  hX : u₁.X = u₂.X
  hA : HEq u₁.A u₂.A
  hf : HEq u₁.f u₂.f

theorem PassSameData.refl {K ι Q P : Type} [Field K] [NumberField K] {n : ℕ}
    {p : Q → P → Fin n → ι} {t_top : ℝ} (a : Pass K ι p t_top) : PassSameData a a :=
  ⟨rfl, rfl, HEq.rfl⟩

theorem TapeSameData.refl {K ι : Type} [Field K] [NumberField K] {S : ι → Sector} {t_top : ℝ}
    (u : Tape K ι S t_top) : TapeSameData u u :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

theorem TapeSameData.of_eq {K ι : Type} [Field K] [NumberField K] {S : ι → Sector} {t_top : ℝ}
    {u₁ u₂ : Tape K ι S t_top} (h : u₁ = u₂) : TapeSameData u₁ u₂ :=
  h ▸ TapeSameData.refl u₁

theorem TapeSameData.append {K ι Q P : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t_top : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    {u₁ u₂ : Tape K ι S t_top} {a₁ a₂ : Pass K ι p t_top}
    (hu : TapeSameData u₁ u₂) (ha : PassSameData a₁ a₂) :
    TapeSameData (Output.append u₁ a₁) (Output.append u₂ a₂) := by
  rcases a₁ with @⟨v₁, ix₁, inst₁, s₁, κ₁, tiles₁, pos₁, unit₁, m₁, com₁⟩
  rcases a₂ with @⟨v₂, ix₂, inst₂, s₂, κ₂, tiles₂, pos₂, unit₂, m₂, com₂⟩
  rcases u₁ with @⟨X₁, finX₁, neX₁, A₁, f₁, ty₁, U₁, finU₁, k₁, act₁, b₁, top₁, low₁⟩
  rcases u₂ with @⟨X₂, finX₂, neX₂, A₂, f₂, ty₂, U₂, finU₂, k₂, act₂, b₂, top₂, low₂⟩
  rcases ha with ⟨rfl, rfl, hs⟩
  rcases hu with ⟨rfl, hA, hf⟩
  have hinst : inst₁ = inst₂ := Subsingleton.elim _ _
  subst hinst
  have hs' : s₁ = s₂ := eq_of_heq hs
  have hA' : A₁ = A₂ := eq_of_heq hA
  have hf' : f₁ = f₂ := eq_of_heq hf
  subst hs'; subst hA'; subst hf'
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

theorem TapeSameData.play {K ι Q P : Type} [Field K] [NumberField K] [Fintype ι]
    {S : ι → Sector} {t_top : ℝ} {n : ℕ} {p : Q → P → Fin n → ι}
    {u₁ u₂ : Tape K ι S t_top} {ds₁ ds₂ : List (Pass K ι p t_top)}
    (hu : TapeSameData u₁ u₂) (hl : List.Forall₂ PassSameData ds₁ ds₂) :
    TapeSameData (Output.play u₁ ds₁) (Output.play u₂ ds₂) := by
  induction hl generalizing u₁ u₂ with
  | nil => exact hu
  | cons ha _ ih => exact ih (hu.append ha)

theorem test_pull_id {K X : Type} [Field K] [NumberField K] {A : Env X}
    (h : A.Local A id) (t : Test K A) : t.pull h = t := by
  induction t using Test.induct with
  | zero => simp
  | run c r =>
    rw [Test.pull_run]
    cases c with
    | tap x => rfl
    | win w D => rfl
  | add a b ha hb => rw [map_add, ha, hb]

private theorem detTapeFleet_sameData_aux {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t}
    (hu : TapeSameData u₁ u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    ∃ hY : (detTapeFleet u₁ F hs).work.Y = (detTapeFleet u₂ F hs).work.Y,
      (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env (Equiv.cast hY) ∧
      (∀ y, (detTapeFleet u₂ F hs).out PUnit.unit (Equiv.cast hY y) =
        (detTapeFleet u₁ F hs).out PUnit.unit y) ∧
      (∀ iso : (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env (Equiv.cast hY),
        (detTapeFleet u₂ F hs).work.aux.pull iso.local = (detTapeFleet u₁ F hs).work.aux) ∧
      (∀ y, (detTapeFleet u₂ F hs).work.proj (Equiv.cast hY y) =
        cast hu.hX ((detTapeFleet u₁ F hs).work.proj y)) ∧
      (detTapeFleet u₁ F hs).work.base = (detTapeFleet u₂ F hs).work.base ∧
      (detTapeFleet u₁ F hs).work.err = (detTapeFleet u₂ F hs).work.err := by
  rcases u₁ with @⟨X₁, finX₁, neX₁, A₁, f₁, ty₁, U₁, finU₁, k₁, act₁, b₁, top₁, low₁⟩
  rcases u₂ with @⟨X₂, finX₂, neX₂, A₂, f₂, ty₂, U₂, finU₂, k₂, act₂, b₂, top₂, low₂⟩
  rcases hu with ⟨hX, hA, hf⟩
  dsimp only at hX hA hf
  subst hX
  have hfin : finX₁ = finX₂ := Subsingleton.elim _ _
  have hne : neX₁ = neX₂ := Subsingleton.elim _ _
  have hA' : A₁ = A₂ := eq_of_heq hA
  have hf' : f₁ = f₂ := eq_of_heq hf
  subst hfin; subst hne; subst hA'; subst hf'
  refine ⟨rfl, isIso_refl _, fun _ => rfl, fun iso => ?_, fun _ => rfl, rfl, rfl⟩
  exact test_pull_id iso.local (detTapeFleet
    ⟨X₁, A₁, f₁, ty₁, U₁, k₁, act₁, b₁, top₁, low₁⟩ F hs).work.aux

def TapeSameData.equivY {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (hu : TapeSameData u₁ u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u₁ F hs).work.Y ≃ (detTapeFleet u₂ F hs).work.Y :=
  Equiv.cast (detTapeFleet_sameData_aux hu F hs).choose

theorem TapeSameData.spec {K ι P Z : Type} [Field K] [NumberField K]
    [Fintype ι] [Fintype Z] {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    {u₁ u₂ : Tape K ι S t} (hu : TapeSameData u₁ u₂)
    (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env (hu.equivY F hs) ∧
    (∀ y, (detTapeFleet u₂ F hs).out PUnit.unit (hu.equivY F hs y) =
      (detTapeFleet u₁ F hs).out PUnit.unit y) ∧
    (∀ iso : (detTapeFleet u₁ F hs).work.env.IsIso (detTapeFleet u₂ F hs).work.env (hu.equivY F hs),
      (detTapeFleet u₂ F hs).work.aux.pull iso.local = (detTapeFleet u₁ F hs).work.aux) ∧
    (∀ y, (detTapeFleet u₂ F hs).work.proj (hu.equivY F hs y) =
      cast hu.hX ((detTapeFleet u₁ F hs).work.proj y)) ∧
    (detTapeFleet u₁ F hs).work.base = (detTapeFleet u₂ F hs).work.base ∧
    (detTapeFleet u₁ F hs).work.err = (detTapeFleet u₂ F hs).work.err :=
  (detTapeFleet_sameData_aux hu F hs).choose_spec

theorem GridPassEnv.jointPasses_sameData {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [IsGalois ℚ E] {X Z M n_coord G m₁ n_kit D_alloc : ℕ}
    [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    (r : Fin G) (z₁ z₂ : Fin m₁) (v : Fin (r₄Card J_sym n_coord)) :
    List.Forall₂ PassSameData (P.jointPasses r z₁ v) (P.jointPasses r z₂ v) := by
  have hrefl : ∀ l : List (Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top),
      List.Forall₂ PassSameData l l := fun l =>
    List.forall₂_same.mpr fun a _ => PassSameData.refl a
  unfold GridPassEnv.jointPasses
  split_ifs
  · exact hrefl _
  · have happ : ∀ (l : List (Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top))
        (a b : Pass E (Parts X Z × Fin n_kit) (pairProj (Parts X Z) n_kit) B.t_top),
        PassSameData a b → List.Forall₂ PassSameData (l ++ [a]) (l ++ [b]) := by
      intro l a b hab
      induction l with
      | nil => exact List.Forall₂.cons hab List.Forall₂.nil
      | cons x xs ih => exact List.Forall₂.cons (PassSameData.refl x) ih
    exact happ _ _ _ ⟨rfl, rfl, HEq.rfl⟩

theorem GridPassEnv.coordTape_basal_sameData {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [IsGalois ℚ E] {X Z M n_coord G m₁ n_kit D_alloc : ℕ}
    [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    {p_site : Fin G} {a : History G (Fin m₁)} (hf : Filled p_site.val a)
    (z₁ z₂ : Fin m₁) (q : Fin G → Fin (r₄Card J_sym n_coord)) :
    TapeSameData
      (coordTape init₀ P.jointPasses (Function.update a p_site (some z₁)) q)
      (coordTape init₀ P.jointPasses (Function.update a p_site (some z₂)) q) := by
  rw [coordTape_update init₀ P.jointPasses hf z₁ q, coordTape_update init₀ P.jointPasses hf z₂ q]
  exact (TapeSameData.refl _).play (P.jointPasses_sameData p_site z₁ z₂ (q p_site))

theorem GridPassEnv.coordTape_basal_eq_of_symOf_zero {E J_sym : Type} [Field E] [NumberField E]
    [Fintype J_sym] [IsGalois ℚ E] {X Z M n_coord G m₁ n_kit D_alloc : ℕ}
    [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t_mesh : ℝ}
    {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    (P : GridPassEnv B) [Nonempty (Parts X Z)]
    {S₀ : Parts X Z × Fin n_kit → Sector}
    (init₀ : (Fin G → Fin (r₄Card J_sym n_coord)) → Tape E (Parts X Z × Fin n_kit) S₀ B.t_top)
    {p_site : Fin G} {a : History G (Fin m₁)} (hf : Filled p_site.val a)
    (z₁ z₂ : Fin m₁) {q : Fin G → Fin (r₄Card J_sym n_coord)}
    (hv : symOf B.e_rk (q p_site) = 0) :
    coordTape init₀ P.jointPasses (Function.update a p_site (some z₁)) q =
      coordTape init₀ P.jointPasses (Function.update a p_site (some z₂)) q := by
  rw [coordTape_update init₀ P.jointPasses hf z₁ q, coordTape_update init₀ P.jointPasses hf z₂ q,
    P.jointPasses_blank_eq p_site z₁ z₂ hv]

/-- Single-coordinate marker + aux test on `detTapeFleet u F hs`. -/
def coordMarkerTest {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    Test K (detTapeFleet u F hs).work.env :=
  u.marks.pull (detTapeFleet u F hs).work.loc + (detTapeFleet u F hs).work.aux

/-- Single-coordinate modular tap test `mod m_val` at depth `h_top`. -/
def coordModTest {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) (h_top : ℝ) (m_val : ℕ) :
    Test K (detTapeFleet u F hs).work.env :=
  ∑ i : Fin b, Test.tap ⟨Cut.full J, fun y => (detTapeFleet u F hs).out PUnit.unit y i,
    ((detTapeFleet u F hs).typed PUnit.unit).post (fun v => v i), m_val⟩ h_top

/-- Single-coordinate full prior test (`coordMarkerTest + coordModTest`). -/
def coordFullTest {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) (h_top : ℝ) (m_val : ℕ) :
    Test K (detTapeFleet u F hs).work.env :=
  coordMarkerTest u F hs + coordModTest u F hs h_top m_val

/-- Single-coordinate page base `work.base + Alphabet.capacity`. -/
def coordBase {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) : ℝ :=
  (detTapeFleet u F hs).work.base + Alphabet.capacity S u.key u.bands u.top

theorem coordMarkerTest_pure {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) :
    (coordMarkerTest u F hs).Pure := by
  have hmarks : u.marks.Pure := by
    simp [Tape.marks, Prior.mark, Test.Pure, Win.marker]
  exact test_pure_add (test_pull_pure _ _ hmarks) (detTapeFleet u F hs).work.taps.pure

theorem coordModTest_pure {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) (h_top : ℝ) (m_val : ℕ) :
    (coordModTest u F hs h_top m_val).Pure :=
  test_pure_sum Finset.univ _ fun _ _ => Test.all_tap _ _ _

theorem coordFullTest_pure {K ι P Z : Type} [Field K] [NumberField K] [Fintype ι] [Fintype Z]
    {S : ι → Sector} {t e H₀ : ℝ} {b d : ℕ}
    {p : PUnit.{1} → P → Fin b → ι} {weight : P → ℝ}
    {I : P → Fin b → Sector} {T : Finset P} {J : Sector}
    (u : Tape K ι S t) (F : Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i) (h_top : ℝ) (m_val : ℕ) :
    (coordFullTest u F hs h_top m_val).Pure :=
  test_pure_add (coordMarkerTest_pure u F hs) (coordModTest_pure u F hs h_top m_val)

theorem testPi_add {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Env (X i)} (t₁ t₂ : ∀ i, Test K (A i)) :
    testPi t₁ + testPi t₂ = testPi (fun i => t₁ i + t₂ i) := by
  unfold testPi
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => ((Test.pull (localPi A i)).map_add _ _).symm

theorem globalPackets_T_eq_testPi {K Λ σ ι₀ P Z : Type} [Field K] [NumberField K]
    [Fintype ι₀] [Fintype Z] {G n b : ℕ} {S₀ : ι₀ → Sector} {t_top e H₀ : ℝ} {d : ℕ}
    {p₀ : PUnit.{1} → P → Fin b → ι₀} {weight : P → ℝ} {I : P → Fin b → Sector}
    {T : Finset P} {J : Sector}
    (init₀ : (Fin G → Fin n) → Tape K ι₀ S₀ t_top)
    (passes : Fin G → σ → Fin n → List (Pass K ι₀ p₀ t_top))
    (F₀ : (Fin G → Fin n) → Factory K Z PUnit.{1} b e (fun _ => H₀) weight I d T J)
    (hs₀ : ∀ q l i, S₀ (p₀ q l i) = I l i)
    (k : Λ → ℕ) (top ω base0 : ℝ) (a : History G σ) (l : Λ) :
    (globalPackets init₀ passes F₀ hs₀ (fun _ => Cut.full J) (fun _ => le_rfl) k top ω base0 a).T l =
      testPi (X := fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.Y)
        (A := fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.env)
        (fun q => coordFullTest (coordTape init₀ passes a q) (F₀ q) hs₀ top (k l)) := by
  change ((testPi fun q => (coordTape init₀ passes a q).marks).pull
        (globalFleet init₀ passes F₀ hs₀ a).work.loc +
      (globalFleet init₀ passes F₀ hs₀ a).work.aux) +
    outputs (modrow (fun _ => Cut.full J) (fun _ => le_rfl) (k l) top)
      (vector_typed (globalFleet init₀ passes F₀ hs₀ a)) = _
  have hm1 : ((testPi fun q => (coordTape init₀ passes a q).marks).pull
        (globalFleet init₀ passes F₀ hs₀ a).work.loc) =
      testPi (A := fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.env)
        (fun q => (coordTape init₀ passes a q).marks.pull
          (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc) := by
    unfold testPi
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (test_pull_pull (localPi (fun q' => (coordTape init₀ passes a q').A) q)
        (globalFleet init₀ passes F₀ hs₀ a).work.loc _).trans
      ((test_pull_congr _ _ rfl _).trans
        (test_pull_pull (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.loc
          (localPi (fun q' => (detTapeFleet (coordTape init₀ passes a q') (F₀ q') hs₀).work.env) q) _).symm)
  have hm2 : outputs (modrow (fun _ => Cut.full J) (fun _ => le_rfl) (k l) top)
        (vector_typed (globalFleet init₀ passes F₀ hs₀ a)) =
      testPi (A := fun q => (detTapeFleet (coordTape init₀ passes a q) (F₀ q) hs₀).work.env)
        (fun q => coordModTest (coordTape init₀ passes a q) (F₀ q) hs₀ top (k l)) := by
    simp only [outputs, Fintype.sum_prod_type, testPi, coordModTest, map_sum, Test.tap,
      Test.pull_run, Cmd.pull, Tap.pull]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ => ?_
    exact congrArg (fun z => Test.run (.tap z) top) (Tap.ext rfl rfl rfl)
  rw [hm1, hm2]
  change (testPi _ + testPi _) + testPi _ = _
  rw [testPi_add, testPi_add]
  rfl

theorem env_isIso_pi_split {α β X₁ Y₁ : Type} [Finite α] [Finite β]
    {D : α → Type} [∀ a, Finite (D a)]
    {E : ∀ a, Env (D a)}
    {ι : Type} [Finite ι] {g₁ : ι ⊕ β ≃ α}
    (eL : X₁ ≃ ∀ i : ι, D (g₁ (.inl i)))
    (eR : Y₁ ≃ ∀ j : β, D (g₁ (.inr j)))
    {AL : Env X₁} {AR : Env Y₁}
    (hL : AL.IsIso (Env.pi fun i => E (g₁ (.inl i))) eL)
    (hR : AR.IsIso (Env.pi fun j => E (g₁ (.inr j))) eR) :
    (Env.pi E).IsIso (AL.prod AR)
      (((eL.prodCongr eR).trans (Equiv.sumPiEquivProdPi (fun s => D (g₁ s))).symm).trans
        (Equiv.piCongrLeft D g₁)).symm := by
  let φ := ((eL.prodCongr eR).trans (Equiv.sumPiEquivProdPi (fun s => D (g₁ s))).symm).trans
    (Equiv.piCongrLeft D g₁)
  suffices h : (AL.prod AR).IsIso (Env.pi E) φ from h.symm
  intro I x y
  constructor
  · rintro ⟨hx, hy⟩ a
    obtain ⟨s, rfl⟩ := g₁.surjective a
    rcases s with i | j
    · have h1 : φ x (g₁ (.inl i)) = eL x.1 i := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      have h2 : φ y (g₁ (.inl i)) = eL y.1 i := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      rw [h1, h2]
      exact (hL I x.1 y.1).mp hx i
    · have h1 : φ x (g₁ (.inr j)) = eR x.2 j := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      have h2 : φ y (g₁ (.inr j)) = eR y.2 j := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      rw [h1, h2]
      exact (hR I x.2 y.2).mp hy j
  · intro h
    refine ⟨(hL I x.1 y.1).mpr fun i => ?_, (hR I x.2 y.2).mpr fun j => ?_⟩
    · have hi := h (g₁ (.inl i))
      have h1 : φ x (g₁ (.inl i)) = eL x.1 i := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      have h2 : φ y (g₁ (.inl i)) = eL y.1 i := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      rwa [h1, h2] at hi
    · have hj := h (g₁ (.inr j))
      have h1 : φ x (g₁ (.inr j)) = eR x.2 j := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      have h2 : φ y (g₁ (.inr j)) = eR y.2 j := by
        dsimp only [φ, Equiv.trans_apply]; rw [Equiv.piCongrLeft_apply_apply]; rfl
      rwa [h1, h2] at hj

theorem testPi_eq_pairedTest_pull {K α ι β X₁ Y₁ : Type} [Field K] [NumberField K]
    [Fintype α] [Fintype ι] [Fintype β]
    {D : α → Type} {E : ∀ a, Env (D a)}
    (g₁ : ι ⊕ β ≃ α)
    (eL : X₁ ≃ ∀ i : ι, D (g₁ (.inl i)))
    (eR : Y₁ ≃ ∀ j : β, D (g₁ (.inr j)))
    {AL : Env X₁} {AR : Env Y₁}
    (hL : AL.IsIso (Env.pi fun i => E (g₁ (.inl i))) eL)
    (hR : AR.IsIso (Env.pi fun j => E (g₁ (.inr j))) eR)
    (t : ∀ a, Test K (E a))
    (f : (∀ a, D a) → X₁ × Y₁) (hf : (Env.pi E).Local (AL.prod AR) f)
    (hfL : ∀ x i, eL (f x).1 i = x (g₁ (.inl i)))
    (hfR : ∀ x j, eR (f x).2 j = x (g₁ (.inr j))) :
    testPi t =
      (pairedTest
        ((testPi (A := fun i => E (g₁ (.inl i))) fun i => t (g₁ (.inl i))).pull hL.local)
        ((testPi (A := fun j => E (g₁ (.inr j))) fun j => t (g₁ (.inr j))).pull hR.local)).pull hf := by
  unfold pairedTest testPi
  simp only [map_add, map_sum]
  rw [← Equiv.sum_comp g₁ (fun a => (t a).pull (localPi E a)), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [test_pull_pull]
    exact test_pull_congr _ _ (funext fun x => (hfL x i).symm) _
  · simp only [test_pull_pull]
    exact test_pull_congr _ _ (funext fun x => (hfR x j).symm) _

end TapeSame

end
end Erdos137.FinalPlan
