import UpFinalPlanBounds
import UpFinalPlanBox
import UpFinalStageTime
import UpFinalStageNoBasal
import UpFinalSheetHelpers
import UpJetMarkPlaced
import ScalarFramePriorMarkerCost

set_option autoImplicit false

namespace Erdos137.FinalSheetAssembly

open NumberField Module Filter Finset Real
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.WindowPrice OAI.NumberTheory.Beal.Jets
open OAI.NumberTheory.Transcendence.Arith ProbeCalculus Cone Jets Profile
open Erdos137.Up Erdos137.Up.Calendar Erdos137.PrimeSplit Erdos137.PrimeSplit.Placement
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Polar
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Scalar.Frame.Cold.Prior.Output
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint
open Erdos137.FinalOpen Erdos137.FinalPlanSetup Erdos137.FinalPlan
open Erdos137.FinalStage Erdos137.FinalClose Erdos137.FinalSheetHelpers
open Erdos137.Price Erdos137.Price.D5 Erdos137.Relative

open scoped Classical BigOperators Topology

noncomputable section

attribute [local instance] Reading.finite Reading.nonempty Erdos137.Relative.Joint.allProfiles
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Single-row old fiber tag at row `r`, symbol `s`, and leaf `y` (excluding active `.inl` when
`includeActive = false`, i.e. at `r = p_sel`). -/
def RowOldFiberTag
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1)) (includeActive : Bool) (y : Parts X Z) : Type :=
  (Σ g : Gal(E/ℚ),
    (Σ j : {j : Fin (Fintype.card J_sym) // s.val ≤ j.val},
      Fin ((B.a_yg y g).n j.1) × Fin (Module.finrank ℚ E)) ⊕
    ((if includeActive then ↥(symActive A y g s) else PEmpty) ⊕
      (↥(Pattern.common (symPatterns A y g)).points ⊕
        RunIndex (B.a_yg y g).n (Module.finrank ℚ E) s)))

instance enumActiveTags (b : Bool) (α : Type) [Fintype α] :
    Fintype (if b then α else PEmpty) := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

instance instFintypeRowOldFiberTag
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (s : Fin (Fintype.card J_sym + 1)) (includeActive : Bool) (y : Parts X Z) :
    Fintype (RowOldFiberTag B s includeActive y) := by
  unfold RowOldFiberTag
  infer_instance

/-- Full old fiber tag across `r = p_sel` (`includeActive = false`) and all `r < p_sel`
(`includeActive = true`) on `(w, i_sym, y)`. -/
def OldFiberTag
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (p_sel : Fin G) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z) : Type :=
  RowOldFiberTag B ((Fintype.equivFin J_sym i_sym).succ) false y ⊕
    Σ r : {r : Fin G // r < p_sel},
      RowOldFiberTag B (symOf B.e_rk (w.1 r.1)) true y

instance instFintypeOldFiberTag
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    (p_sel : Fin G) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z) :
    Fintype (OldFiberTag B p_sel u₀ w i_sym y) := by
  unfold OldFiberTag; infer_instance

def rowOldFiberAct
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    {s : Fin (Fintype.card J_sym + 1)} {inc : Bool} {y : Parts X Z}
    (tag : RowOldFiberTag B s inc y) : Gal(E/ℚ) :=
  tag.1

def oldFiberAct
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    {B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp}
    {p_sel : Fin G} {u₀ : Fin (r₄Card J_sym n_coord)}
    {w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀}
    {i_sym : J_sym} {y : Parts X Z}
    (tag : OldFiberTag B p_sel u₀ w i_sym y) : Gal(E/ℚ) :=
  match tag with
  | .inl t => rowOldFiberAct t
  | .inr ⟨_, t⟩ => rowOldFiberAct t

/-- Slot assignment into `Past.Index A.m i₀ X Z` for a `RowOldFiberTag` at row `r`. -/
def rowOldFiberSlot
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {i₀ : Fin (G * (m₁ + fillerCount A B.a_yg))}
    (r : Fin G) (z_eff : Fin m₁)
    (h_fill : ∀ idx : Fin (fillerCount A B.a_yg),
      i₀ < filler G m₁ (fillerCount A B.a_yg) (r, idx))
    (s : Fin (Fintype.card J_sym + 1)) (inc : Bool)
    (h_cand : inc = true → i₀ < candidate G m₁ (fillerCount A B.a_yg) (r, z_eff))
    (y : Parts X Z) (tag : RowOldFiberTag B s inc y) :
    Past.Index A.m i₀ X Z :=
  match tag with
  | ⟨g, .inl ⟨⟨j, _⟩, (i_f, d_f)⟩⟩ =>
      (⟨filler G m₁ (fillerCount A B.a_yg) (r, runFillerIdx A B.a_yg j y g i_f d_f),
        h_fill _⟩, .inr (), y)
  | ⟨g, .inr (.inl u_act)⟩ =>
      match inc, h_cand, u_act with
      | false, _, u_e => u_e.elim
      | true, hc, u_m =>
          (⟨candidate G m₁ (fillerCount A B.a_yg) (r, z_eff), hc rfl⟩,
           .inl u_m.1, y)
  | ⟨g, .inr (.inr (.inl c))⟩ =>
      (⟨filler G m₁ (fillerCount A B.a_yg) (r, commonFillerIdx A B.a_yg y g c),
        h_fill _⟩, .inr (), y)
  | ⟨g, .inr (.inr (.inr r_run))⟩ =>
      (⟨filler G m₁ (fillerCount A B.a_yg)
          (r, runFillerIdx A B.a_yg (PrimeSplit.earlier s r_run.1) y g r_run.2.1 r_run.2.2),
        h_fill _⟩, .inr (), y)

/-- Extract the filled candidate `z_r : Fin m₁` at `r < p_sel` from `Filled p_sel.val a_base`. -/
def filledCandAt {G m₁ : ℕ} {p_sel : Fin G} {a_base : History G (Fin m₁)}
    (hf : Filled p_sel.val a_base) (r : {r : Fin G // r < p_sel}) : Fin m₁ :=
  (Option.ne_none_iff_exists.mp (fun hnone => Nat.not_lt.mpr ((hf r.1).mp hnone) r.2)).choose

theorem filledCandAt_spec {G m₁ : ℕ} {p_sel : Fin G} {a_base : History G (Fin m₁)}
    (hf : Filled p_sel.val a_base) (r : {r : Fin G // r < p_sel}) :
    a_base r.1 = some (filledCandAt hf r) :=
  ((Option.ne_none_iff_exists.mp (fun hnone => Nat.not_lt.mpr ((hf r.1).mp hnone) r.2)).choose_spec).symm

/-- Full `Past.Index` slot assignment on `OldFiberTag`. -/
def oldFiberSlot
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z)
    (tag : OldFiberTag B p_sel u₀ w i_sym y) :
    Past.Index A.m (candidate G m₁ (fillerCount A B.a_yg) (p_sel, i_sel)) X Z :=
  match tag with
  | .inl t =>
      rowOldFiberSlot B p_sel i_sel (fun idx => before_fillers p_sel i_sel idx)
        ((Fintype.equivFin J_sym i_sym).succ) false (fun h => Bool.noConfusion h) y t
  | .inr ⟨r, t⟩ =>
      let z_r := filledCandAt hf r
      let z_eff : Fin m₁ := if symOf B.e_rk (w.1 r.1) = 0 then ⟨0, B.hm₁.pos⟩ else z_r
      rowOldFiberSlot B r.1 z_eff
        (fun idx => candidate_lt_earlier_row r.2 i_sel (.inr idx))
        (symOf B.e_rk (w.1 r.1)) true
        (fun _ => candidate_lt_earlier_row r.2 i_sel (.inl z_eff)) y t

@[simp] theorem oldFiberSlot_part
    {E J_sym : Type} [Field E] [NumberField E] [Fintype J_sym] [IsGalois ℚ E]
    {X Z M n_coord G m₁ n_kit D_alloc : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
    {t_mesh : ℝ} {V U : J_sym → Actual E} {fee : J_sym → ℝ}
    {D_leaf : ∀ i, LeafData hζ t_mesh X Z (V i) (fee i)}
    {A : Arrangement hζ V U fee D_leaf} {C_alloc C₀ : ℝ} {T_supp : Finset (FinPlace E)}
    (B : GridAllocBase A n_coord G m₁ n_kit C_alloc C₀ D_alloc T_supp)
    {p_sel : Fin G} {a_base : History G (Fin m₁)} (hf : Filled p_sel.val a_base)
    (i_sel : Fin m₁) (u₀ : Fin (r₄Card J_sym n_coord))
    (w : OtherWords (m := fun _ : Fin G => r₄Card J_sym n_coord) p_sel u₀)
    (i_sym : J_sym) (y : Parts X Z)
    (tag : OldFiberTag B p_sel u₀ w i_sym y) :
    (oldFiberSlot B hf i_sel u₀ w i_sym y tag).2.2 = y := by
  rcases tag with t | ⟨r, t⟩ <;>
    rcases t with ⟨g, ⟨⟨j, _⟩, _⟩ | (u_act | (c | r_run))⟩
  · rfl
  · exact u_act.elim
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end
end Erdos137.FinalSheetAssembly

#print axioms Erdos137.FinalSheetAssembly.filledCandAt_spec
#print axioms Erdos137.FinalSheetAssembly.oldFiberSlot_part
