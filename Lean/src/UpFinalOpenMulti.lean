import UpFinalOpenLower
import ScalarFrameShadowCanvas
import ScalarFrameCarryCompact
import UpAllocate

namespace Erdos137.FinalOpen

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open NumberField Finset Real
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open Erdos137.Up Erdos137.Scalar.Sink Erdos137.Relative
open Erdos137.Calibration Erdos137.Calibration.Edge Erdos137.Calibration.Edge.Joint Erdos137.Price
open scoped Classical BigOperators
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh

noncomputable section
set_option autoImplicit false

/-! ### Part 1: Explicit Multi-Leaf `partsCircuit` over `Parts X Z` -/

/-- Lift the angle slope threshold of a `Shadow.Circuit` from `η` to any `e ≥ η`. -/
def circuitWeaken {K P : Type} [Field K] {n : ℕ} {η e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    (hηe : η ≤ e) :
    Circuit K P n η w I d T J → Circuit K P n e w I d T J
  | .leaf l hw hi M => .leaf l hw hi M
  | .gate a he hd left right B =>
      .gate a (he.trans hηe) hd (circuitWeaken hηe left) (circuitWeaken hηe right) B

/-- Root sector `J` produced by `Shadow.dyadicCanvas` over `Parts X Z`. -/
def partsJ (X Z d₀ : ℕ) (η : ℝ) (hz : Z + 1 = 2 ^ d₀)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) : Sector :=
  (dyadicCanvas (Bool × Cell X) hz hN).choose

/-- Equal-mass leaf sector assignment `f : Parts X Z → Sector` produced by `Shadow.dyadicCanvas`. -/
def partsLeafSectors (X Z d₀ : ℕ) (η : ℝ) (hz : Z + 1 = 2 ^ d₀)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) : Parts X Z → Sector :=
  (dyadicCanvas (Bool × Cell X) hz hN).choose_spec.choose

theorem partsJ_mass (X Z d₀ : ℕ) (η : ℝ) (hz : Z + 1 = 2 ^ d₀)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) :
    (partsJ X Z d₀ η hz hN).mass = η ^ 2 / 100 :=
  (dyadicCanvas (Bool × Cell X) hz hN).choose_spec.choose_spec.1

theorem partsLeafSectors_mass (X Z d₀ : ℕ) (η : ℝ) (hz : Z + 1 = 2 ^ d₀)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) (l : Parts X Z) :
    (partsLeafSectors X Z d₀ η hz hN l).mass = η ^ 2 / 100 :=
  (dyadicCanvas (Bool × Cell X) hz hN).choose_spec.choose_spec.2.1 l

/-- Explicit `Shadow.Canvas` over `Parts X Z` (`d = 0, T = univ`). -/
def partsCanvas (X Z d₀ : ℕ) (η : ℝ) (hz : Z + 1 = 2 ^ d₀)
    (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) :
    Canvas portion η (partsLeafSectors X Z d₀ η hz hN) 0 univ (partsJ X Z d₀ η hz hN) :=
  Classical.choice (dyadicCanvas (Bool × Cell X) hz hN).choose_spec.choose_spec.2.2

/-- Explicit binary tree `Circuit` over `Parts X Z` (`d = 0, T = univ`) built from `Canvas.build`
and lifted to `e ≥ η` via `circuitWeaken`, ready for `Model.start r.matrix`. -/
def partsCircuit (K : Type) [Field K] (X Z d₀ n : ℕ) (η e : ℝ)
    (hz : Z + 1 = 2 ^ d₀) (hN : Narrow η (maxDepth (Bool × Cell X) Z d₀)) (hηe : η ≤ e)
    (M₀ : Parts X Z → Fin n → Vec K n) (B₀ : Bil K n) :
    Circuit K (Parts X Z) n e portion (fun l _ => partsLeafSectors X Z d₀ η hz hN l) 0 univ
      (partsJ X Z d₀ η hz hN) :=
  circuitWeaken hηe ((partsCanvas X Z d₀ η hz hN).build M₀ B₀)

/-- Maximum leaf depth of a `Circuit`. -/
def circuitMaxDepth {K P : Type} [Field K] {n : ℕ} {e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} :
    ∀ {d : ℕ} {T : Finset P} {J : Sector}, Circuit K P n e w I d T J → ℕ
  | d, _, _, .leaf _ _ _ _ => d
  | _, _, _, .gate _ _ _ left right _ => max (circuitMaxDepth left) (circuitMaxDepth right)

theorem leaf_le_circuitMaxDepth {K P : Type} [Field K] {n : ℕ} {e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} :
    ∀ {d : ℕ} {T : Finset P} {J : Sector} (C : Circuit K P n e w I d T J),
      d ≤ circuitMaxDepth C
  | _, _, _, .leaf _ _ _ _ => le_rfl
  | _, _, _, .gate _ _ _ left _ _ => by
      have hl := leaf_le_circuitMaxDepth left
      simp only [circuitMaxDepth]
      omega

/-- Subtree field arity at a fixed `Pool.Kit` place `i : Pool.Places T`. -/
def cirArity {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector},
      Circuit K (Leaves J₀ Z) n e portion I d T_s J → ℕ
  | _, _, _, .leaf l _ _ _ => Pool.Kit.extent l T n d_kit a₀ b₀ i
  | _, _, _, .gate _ _ _ left _ _ => 2 * cirArity _r a₀ b₀ i left

/-- Full root field length `N_i = Pool.depths T n (denom * d_kit) (denom * a₀) (denom * b₀) i`. -/
abbrev poolKit_fullExtent {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) : ℕ :=
  Pool.depths T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀) i

/-- Full root modulus vector matching `poolKit_fullExtent`. -/
abbrev multiLeaf_uMod {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) : Fin n → ℕ :=
  Pool.widths v T n (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)

theorem cirArity_spec {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J),
      2 ^ d * cirArity r a₀ b₀ i C = poolKit_fullExtent r a₀ b₀ i
  | _, _, _, .leaf l hw _ _ => Pool.Kit.binary_length l hw i
  | d, _, _, .gate _ _ _ left _ _ => by
      have ih := cirArity_spec r a₀ b₀ i left
      dsimp [cirArity]
      rw [pow_succ'] at ih
      linarith

theorem cirArity_left_eq_right {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector}
    {d : ℕ} {T_s U_s : Finset (Leaves J₀ Z)} {J_L J_R : Sector}
    (left : Circuit K (Leaves J₀ Z) n e portion I (d + 1) T_s J_L)
    (right : Circuit K (Leaves J₀ Z) n e portion I (d + 1) U_s J_R) :
    cirArity r a₀ b₀ i right = cirArity r a₀ b₀ i left := by
  have hl := cirArity_spec r a₀ b₀ i left
  have hr := cirArity_spec r a₀ b₀ i right
  exact mul_left_cancel₀ (by positivity : (2 ^ (d + 1) : ℕ) ≠ 0) (hr.trans hl.symm)

theorem cirArity_root {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector}
    {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C : Circuit K (Leaves J₀ Z) n e portion I 0 T_s J) :
    cirArity r a₀ b₀ i C = poolKit_fullExtent r a₀ b₀ i := by
  simpa using cirArity_spec r a₀ b₀ i C

theorem poolKit_fullExtent_pos {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (i : Pool.Places T) :
    0 < poolKit_fullExtent r a₀ b₀ i := by
  have hden : 0 < Pool.denom J₀ Z := by
    simp only [Pool.denom, Erdos137.Scalar.Sink.smallLeaves]
    positivity
  cases i with
  | inl u =>
      simp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Pool.marked,
        Sum.elim_inl, Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply,
        true_and]
      have : 0 < n * (Pool.denom J₀ Z * a₀) := Nat.mul_pos r.hn (Nat.mul_pos hden ha₀)
      omega
  | inr u =>
      have hm : Carry.multiplicity T u.1 ≠ 0 := (Closed.present r.closed u.1).mpr u.2
      have hmpos : 0 < Carry.multiplicity T u.1 := Nat.pos_of_ne_zero hm
      simp only [poolKit_fullExtent, Pool.depths, Context.layers, Pool.orders, Pool.marked,
        Sum.elim_inr, Finset.mem_map, Finset.mem_univ, Function.Embedding.inl_apply,
        reduceCtorEq, and_false, exists_false, ↓reduceIte, add_zero]
      exact Nat.mul_pos r.hn (Nat.mul_pos hmpos (Nat.mul_pos hden hb₀))

theorem cirArity_pos {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (i : Pool.Places T)
    {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector}
    {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J) :
    0 < cirArity r a₀ b₀ i C := by
  have hspec := cirArity_spec r a₀ b₀ i C
  have hpos := poolKit_fullExtent_pos r ha₀ hb₀ i
  rw [← hspec] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-! ### Part 2: Deterministic Multi-Leaf `Fleet` in `Type 1` (`Circuit.run`, no `.choose`) -/

/-- Input alphabet `∀ l : Leaves J₀ Z, Symbols l` for a multi-leaf `Pool.Kit` fleet. -/
abbrev MultiLeafInput {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) : Type :=
  ∀ l : Leaves J₀ Z, Pool.Kit.Symbols (d := d_kit) l v T n a₀ b₀

instance multiLeafInput_finite {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) : Finite (MultiLeafInput r a₀ b₀) := by
  have : ∀ l : Leaves J₀ Z, Finite (Pool.Kit.Symbols (d := d_kit) l v T n a₀ b₀) :=
    fun l => poolKit_symbols_finite l a₀ b₀
  infer_instance

instance multiLeafInput_nonempty {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) : Nonempty (MultiLeafInput r a₀ b₀) :=
  ⟨fun _ => 0⟩

/-- Product environment `Env.pi (fun l => Env.atom (f l) (Symbols l))` on `MultiLeafInput`. -/
def multiLeafEnv {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) : Env (MultiLeafInput r a₀ b₀) :=
  Env.pi fun l => Env.atom (f l) (Pool.Kit.Symbols (d := d_kit) l v T n a₀ b₀)

/-- Leaf signal extraction `r.signal l a₀ b₀ (sym l)` on `MultiLeafInput`. -/
def multiLeafRaw {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) : PUnit.{1} → Leaves J₀ Z → MultiLeafInput r a₀ b₀ → Vec K n :=
  fun _ l sym => r.signal l a₀ b₀ (sym l)

theorem multiLeafRaw_typed {K : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) :
    ∀ q l i, (multiLeafEnv r f a₀ b₀).Typed (f l) (fun sym => multiLeafRaw r a₀ b₀ q l sym i) := by
  intro _ l i sym sym' hrel
  have hl : sym l = sym' l := (hrel l) le_rfl
  exact congrArg (fun u => r.signal l a₀ b₀ u i) hl

/-- Deterministic implanted `Factory` via `Model.start r.matrix`. -/
def multiLeafFactory {K S₁ : Type} [Field K] [NumberField K] [Fintype S₁]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J) :
    Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J :=
  let _ : NeZero n := ⟨r.hn.ne'⟩
  Model.start r.matrix F₀ r.ctx.δ

/-- Deterministic single-coordinate (`Q = PUnit`) multi-leaf `Fleet` built directly in `Type 1`
from `Fleet.empty.append` and `Circuit.run`, without hiding `work` behind `launch_fleet.choose`. -/
def multiLeafFleet {K S₁ : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) :
    Fleet (multiLeafEnv r f a₀ b₀) (multiLeafRaw r a₀ b₀) e (fun _ => H_f) portion
      (fun l _ => f l) 0 univ J univ :=
  let _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  let _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  let F := multiLeafFactory r F₀
  let F_empty := Fleet.empty (multiLeafEnv r f a₀ b₀) (multiLeafRaw r a₀ b₀) e (fun _ => H_f)
    portion (fun l _ => f l) 0 univ J
  have hU : insert PUnit.unit (∅ : Finset PUnit.{1}) = univ := by ext x; cases x; simp
  hU ▸ F_empty.append F.b PUnit.unit (F.D PUnit.unit) (F.pos PUnit.unit) F.slack
    (multiLeafRaw_typed r f a₀ b₀ PUnit.unit)

theorem multiLeafFleet_robust {K S₁ : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) :
    Robust (multiLeafFleet r F₀ a₀ b₀).work := by
  let _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  let _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  let F := multiLeafFactory r F₀
  exact (Robust.start K (multiLeafEnv r f a₀ b₀)).join
    (Erdos137.Scalar.Frame.Cold.Prior.robust_run F.b (F.pos PUnit.unit) F.slack (F.D PUnit.unit)
      (through_typed (multiLeafRaw_typed r f a₀ b₀ PUnit.unit) (Stage.start K _)))

theorem multiLeafFleet_verified {K S₁ : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) :
    Verified (multiLeafFleet r F₀ a₀ b₀) (multiLeafFactory r F₀).D := by
  let _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  let _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  let F := multiLeafFactory r F₀
  have hEmpty : Verified
      (Fleet.empty (multiLeafEnv r f a₀ b₀) (multiLeafRaw r a₀ b₀) e (fun _ => H_f)
        portion (fun l _ => f l) 0 univ J) F.D :=
    fun _ _ _ _ _ h => (notMem_empty _ h).elim
  have hU : insert PUnit.unit (∅ : Finset PUnit.{1}) = univ := by ext x; cases x; simp
  intro v' κ' L W z hz q hq
  exact Verified.append (v := v') (κ := κ') F.b F.D (multiLeafRaw_typed r f a₀ b₀) F.pos F.slack _
    hEmpty PUnit.unit L W z hz q (hU.symm ▸ hq)

theorem multiLeafFleet_portable {K S₁ : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) {s : ℝ} (hs : 0 ≤ s) (hsu : s ≤ H_f) :
    Carry.Portable (multiLeafFleet r F₀ a₀ b₀).work s := by
  let _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  let _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  let F := multiLeafFactory r F₀
  exact (Carry.Portable.start K (multiLeafEnv r f a₀ b₀) s).join
    (Carry.Portable.run F.b _ (F.pos PUnit.unit) F.slack hs hsu (F.D PUnit.unit)
      (through_typed (multiLeafRaw_typed r f a₀ b₀ PUnit.unit) (Stage.start K _)))

theorem multiLeafFleet_err_le {K S₁ : Type} [Field K] [NumberField K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e : ℝ} {H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) :
    (multiLeafFleet r F₀ a₀ b₀).work.err ≤
      (multiLeafFactory r F₀).allowance (multiLeafRaw r a₀ b₀) := by
  let _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  let _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  let F := multiLeafFactory r F₀
  have hbound := ((F.D PUnit.unit).error_bound F.b (F.pos PUnit.unit) F.slack
    (fun l => radius_nonneg F.b (multiLeafRaw r a₀ b₀ PUnit.unit l))
    (through_typed (multiLeafRaw_typed r f a₀ b₀ PUnit.unit) (Stage.start K _))
    (fun l t => Shadow.fits F.b (multiLeafRaw r a₀ b₀ PUnit.unit l) (Stage.start K _ |>.proj t))
    le_rfl le_rfl)
  change ((F.D PUnit.unit).run F.b (F.pos PUnit.unit) F.slack _).work.err +
      (Stage.start K (multiLeafEnv r f a₀ b₀)).err ≤ _
  rw [show (Stage.start K (multiLeafEnv r f a₀ b₀)).err = 0 from rfl, add_zero]
  change _ ≤ ∑ _ : PUnit.{1}, _
  rw [@Finset.univ_unique PUnit.{1}, Finset.sum_singleton]
  dsimp [Factory.size, F]
  rw [zero_add, Finset.card_univ] at hbound
  rw [zero_add]
  exact hbound

/-! ### Part 3: Multi-Leaf `PureGate` + `Compact` Tree Compilation (`Chart.join`, `Terms.Rising`, `GoodOpening`) -/

/-- Leaf subset coordinate space `∀ l : T_s, Fin (extent l ... i) → FieldAt (r.ctx.v i)`. -/
abbrev LeafSlice {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (T_s : Finset (Leaves J₀ Z)) : Type :=
  ∀ l : ↥T_s, Fin (Pool.Kit.extent l.1 T n d_kit a₀ b₀ i) → Local.FieldAt (r.ctx.v i)

instance leafSlice_finite {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (T_s : Finset (Leaves J₀ Z)) :
    Finite (LeafSlice r a₀ b₀ i T_s) := by
  have : Finite (Local.FieldAt (r.ctx.v i)) := Local.finite (r.ctx.v i)
  infer_instance

instance leafSlice_nonempty {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (T_s : Finset (Leaves J₀ Z)) :
    Nonempty (LeafSlice r a₀ b₀ i T_s) :=
  ⟨fun _ _ => 0⟩

/-- Environment `Env.pi` on a leaf subset `T_s`. -/
def leafEnv {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    (T_s : Finset (Leaves J₀ Z)) : Env (LeafSlice r a₀ b₀ i T_s) :=
  Env.pi fun l =>
    Env.atom (f l.1) (Fin (Pool.Kit.extent l.1 T n d_kit a₀ b₀ i) → Local.FieldAt (r.ctx.v i))

def leafSliceSingletonEquiv {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (l : Leaves J₀ Z) :
    (Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i) → Local.FieldAt (r.ctx.v i)) ≃
      LeafSlice r a₀ b₀ i {l} where
  toFun v l' k := v (k.cast (congrArg (fun u => Pool.Kit.extent u T n d_kit a₀ b₀ i)
    (Finset.mem_singleton.mp l'.2)))
  invFun w := w ⟨l, Finset.mem_singleton_self l⟩
  left_inv v := by ext k; rfl
  right_inv w := by
    ext ⟨l', hl'⟩ k
    have hEq : l' = l := Finset.mem_singleton.mp hl'
    subst hEq
    rfl

theorem leafSliceSingleton_isIso {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T) (l : Leaves J₀ Z) :
    (Env.atom (f l) (Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i) → Local.FieldAt (r.ctx.v i))).IsIso
      (leafEnv r f a₀ b₀ i {l}) (leafSliceSingletonEquiv r a₀ b₀ i l) := by
  intro J' x y
  constructor
  · intro h ⟨l', hl'⟩ hJ'
    have hEq : l' = l := Finset.mem_singleton.mp hl'
    subst hEq
    exact congrArg (fun g => leafSliceSingletonEquiv r a₀ b₀ i l' g ⟨l', hl'⟩) (h hJ')
  · intro h hJ'
    apply (leafSliceSingletonEquiv r a₀ b₀ i l).injective
    ext ⟨l', hl'⟩ k
    have hEq : l' = l := Finset.mem_singleton.mp hl'
    subst hEq
    exact congrFun (h ⟨l', hl'⟩ hJ') k

@[reducible] private def unionCls {α : Type*} (s t : Finset α) : Finset α :=
  @Union.union (Finset α) (@Finset.instUnion α (fun a b => Classical.propDecidable (a = b))) s t

private theorem mem_unionCls_left {α : Type*} {s t : Finset α} {x : α} (hx : x ∈ s) :
    x ∈ unionCls s t := by
  let _ : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  exact Finset.mem_union_left t hx

private theorem mem_unionCls_right {α : Type*} (s : Finset α) {t : Finset α} {x : α}
    (hx : x ∈ t) : x ∈ unionCls s t := by
  let _ : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  exact Finset.mem_union_right s hx

def leafSliceUnionEquiv {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {T_L T_R : Finset (Leaves J₀ Z)} (hd : Disjoint T_L T_R)
    [d_eq : DecidableEq (Leaves J₀ Z)] :
    LeafSlice r a₀ b₀ i T_L × LeafSlice r a₀ b₀ i T_R ≃ LeafSlice r a₀ b₀ i (T_L ∪ T_R) where
  toFun p l := if hl : l.1 ∈ T_L then p.1 ⟨l.1, hl⟩ else
    p.2 ⟨l.1, (Finset.mem_union.mp l.2).resolve_left hl⟩
  invFun w := (fun l => w ⟨l.1, Finset.mem_union_left _ l.2⟩,
               fun l => w ⟨l.1, Finset.mem_union_right _ l.2⟩)
  left_inv p := by
    ext l k
    · dsimp only
      simp [l.2]
    · dsimp only
      have hnot : l.1 ∉ T_L := fun h => Finset.disjoint_left.mp hd h l.2
      simp [hnot]
  right_inv w := by
    ext ⟨l, hl⟩ k
    dsimp only
    by_cases hL : l ∈ T_L <;> simp [hL]

theorem leafSliceUnion_isIso {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {T_L T_R : Finset (Leaves J₀ Z)} (hd : Disjoint T_L T_R)
    [d_eq : DecidableEq (Leaves J₀ Z)] :
    ((leafEnv r f a₀ b₀ i T_L).prod (leafEnv r f a₀ b₀ i T_R)).IsIso
      (leafEnv r f a₀ b₀ i (T_L ∪ T_R)) (leafSliceUnionEquiv r a₀ b₀ i hd) := by
  intro J' x y
  constructor
  · intro h ⟨l, hl⟩ hJ'
    by_cases hL : l ∈ T_L
    · have := h.1 ⟨l, hL⟩ hJ'
      simpa [leafSliceUnionEquiv, hL] using this
    · have hR : l ∈ T_R := (Finset.mem_union.mp hl).resolve_left hL
      have := h.2 ⟨l, hR⟩ hJ'
      simpa [leafSliceUnionEquiv, hL] using this
  · intro h
    refine ⟨fun ⟨l, hl⟩ hJ' => ?_, fun ⟨l, hl⟩ hJ' => ?_⟩
    · have := h ⟨l, Finset.mem_union_left _ hl⟩ hJ'
      simpa [leafSliceUnionEquiv, hl] using this
    · have hnot : l ∉ T_L := fun hL => Finset.disjoint_left.mp hd hL hl
      have := h ⟨l, Finset.mem_union_right _ hl⟩ hJ'
      simpa [leafSliceUnionEquiv, hnot] using this

def leafSliceUnivEquiv {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) :
    MultiLeafInput r a₀ b₀ ≃ ∀ i : Pool.Places T, LeafSlice r a₀ b₀ i univ where
  toFun sym i l := r.digits l.1 a₀ b₀ (sym l.1) i
  invFun w l := (r.digits l a₀ b₀).symm (fun i => w i ⟨l, Finset.mem_univ l⟩)
  left_inv sym := by
    funext l
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    ext i ⟨l, hl⟩ k
    simp only [Equiv.apply_symm_apply]

theorem leafSliceUniv_isIso {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) :
    (multiLeafEnv r f a₀ b₀).IsIso
      (Env.pi fun i : Pool.Places T => leafEnv r f a₀ b₀ i univ)
      (leafSliceUnivEquiv r a₀ b₀) := by
  intro J' x y
  constructor
  · intro h i ⟨l, _⟩ hJ'
    have hl : x l = y l := (h l) hJ'
    exact congrArg (fun u => r.digits l a₀ b₀ u i) hl
  · intro h l hJ'
    apply (r.digits l a₀ b₀).injective
    ext i k
    exact congrFun (h i ⟨l, Finset.mem_univ l⟩ hJ') k

theorem ringTree_cast {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
    {F : Type} [Field F] [Finite F]
    {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {U : Read L.series (fun _ => A)} {I : Sector} {t b ε : ℝ}
    {m₁ m₂ : ℕ} (hm : m₂ = m₁) {x : X → Fin m₂ → F}
    (ht : RingTree L F U x I t b ε) :
    RingTree L F U (fun u j => x u (j.cast hm.symm)) I t b ε := by
  subst hm
  exact ht

theorem pureGateStage_err_le {K X Y : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {A : Env X} {B : Env Y} {F : Type} [Field F] [Finite F]
    {n m : ℕ} {H ℓ : ℝ} {a : OAI.NumberTheory.Beal.Angle}
    {x : X → Fin n → F} {y : Y → Fin n → F}
    (g : Vec K m →+ (Fin (2 * n) → F)) (hg : Function.Surjective g)
    (hx : A.Typed a.left x) (hy : B.Typed a.right y) (hh : 0 ≤ H) (hs : 0 ≤ ℓ) :
    (PureGate.stage g hg hx hy hh hs).err ≤
      rate (m * (Module.finrank ℚ K : ℝ)) H (Real.log (Nat.card (Fin (2 * n) → F))) ℓ := by
  let Z := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
  have hm : (Nat.card (Fin m × Z) : ℝ) = m * (Module.finrank ℚ K : ℝ) := by
    rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul, ← RingOfIntegers.rank,
      Module.finrank_eq_card_basis (RingOfIntegers.basis K), Nat.card_eq_fintype_card]
  change overhead (Jets.output a) (Nat.card (Fin m × Z)) H (radius _ (PureGate.raw g hg x y)) ℓ ≤ _
  rw [← hm]
  exact overhead_le a (Nat.cast_nonneg _) hh le_rfl (radius_nonneg _ _)
    (PureGate.radius_bound g hg x y) hs

/-- Recursive witness of field-gate fragments and leaf projections along a `Circuit`. -/
def PureNode {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_pg : ℝ) :
    ∀ {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J),
      W.Val (fun _ => LeafSlice r a₀ b₀ i T_s) →
      W.Val (fun _ => Fin (cirArity r a₀ b₀ i C_sub) → Local.FieldAt (r.ctx.v i)) → Prop
  | _, _, _, _, .leaf l _ _ _, lf, val =>
      val = fun j u => lf j u ⟨l, Finset.mem_singleton_self l⟩
  | _, d, _, _, .gate (T := T_L) a he hd left right B, lf, val =>
      let hGateArity : 2 * cirArity r a₀ b₀ i left =
          cirArity r a₀ b₀ i (.gate a he hd left right B) := by simp [cirArity]
      ∃ (vL : W.Val (fun _ => Fin (cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
        (vR : W.Val (fun _ => Fin (cirArity r a₀ b₀ i right) → Local.FieldAt (r.ctx.v i))),
        PureNode r f a₀ b₀ i H_pg left
          (fun j u l => lf j u ⟨l.1, mem_unionCls_left l.2⟩) vL ∧
        PureNode r f a₀ b₀ i H_pg right
          (fun j u l => lf j u ⟨l.1, mem_unionCls_right T_L l.2⟩) vR ∧
        Sample W a.mid (fun j u (k : Fin (2 * cirArity r a₀ b₀ i left)) =>
          val j u (k.cast hGateArity)) ∧
        W.Has (mask a.all a.mid (levelTop H_pg d) (Fin (2 * cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
          (fun j u => convolve (vL j u)
            (fun k => vR j u (k.cast (cirArity_left_eq_right r a₀ b₀ i left right).symm)) -
              fun k => val j u (k.cast hGateArity))


private theorem pureNode_leaf {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_pg : ℝ)
    {e : ℝ} {d : ℕ} {J : Sector} {l : Leaves J₀ Z} (hw : portion l = 1 / (2 : ℝ) ^ d)
    (hi : ∀ _ : Fin n, f l = J) (M : Fin n → Vec K n)
    (x : W.Val (fun _ => Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i) → Local.FieldAt (r.ctx.v i))) :
    PureNode r f a₀ b₀ i H_pg (.leaf (e := e) (J := J) l hw hi M)
      (fun j u => leafSliceSingletonEquiv r a₀ b₀ i l (x j u)) x := by
  have h0 : ∀ (y : W.Val (fun _ =>
        Fin (cirArity r a₀ b₀ i (.leaf (e := e) (J := J) l hw hi M)) → Local.FieldAt (r.ctx.v i))),
      (∀ j u (k : Fin (cirArity r a₀ b₀ i (.leaf (e := e) (J := J) l hw hi M))),
        y j u k = leafSliceSingletonEquiv r a₀ b₀ i l (x j u) ⟨l, Finset.mem_singleton_self l⟩
          (k.cast (by simp [cirArity]))) →
      PureNode r f a₀ b₀ i H_pg (.leaf (e := e) (J := J) l hw hi M)
        (fun j u => leafSliceSingletonEquiv r a₀ b₀ i l (x j u)) y := by
    intro y hy
    rw [PureNode.eq_def]
    dsimp only
    funext j u k
    exact (hy j u k).trans (congrArg _ (Fin.ext rfl))
  exact h0 x (fun j u k => by simp [leafSliceSingletonEquiv]; rfl)

private theorem pureNode_gate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_pg : ℝ)
    {e : ℝ} {d : ℕ} {T_L T_R : Finset (Leaves J₀ Z)}
    {a : OAI.NumberTheory.Beal.Angle} {he : a.η ≤ e} {hd : Disjoint T_L T_R}
    {left : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) (d + 1) T_L a.left}
    {right : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) (d + 1) T_R a.right}
    {B : Bil K n}
    {lf : W.Val (fun _ => LeafSlice r a₀ b₀ i (unionCls T_L T_R))}
    {val : W.Val (fun _ => Fin (cirArity r a₀ b₀ i (.gate a he hd left right B)) → Local.FieldAt (r.ctx.v i))}
    (vL : W.Val (fun _ => Fin (cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
    (vR : W.Val (fun _ => Fin (cirArity r a₀ b₀ i right) → Local.FieldAt (r.ctx.v i)))
    (hL : PureNode r f a₀ b₀ i H_pg left (fun j u l => lf j u ⟨l.1, mem_unionCls_left l.2⟩) vL)
    (hR : PureNode r f a₀ b₀ i H_pg right (fun j u l => lf j u ⟨l.1, mem_unionCls_right T_L l.2⟩) vR)
    (hS : Sample W a.mid (fun j u (k : Fin (2 * cirArity r a₀ b₀ i left)) =>
      val j u (k.cast (by simp [cirArity]))))
    (hH : W.Has (mask a.all a.mid (levelTop H_pg d) (Fin (2 * cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
      (fun j u => convolve (vL j u)
        (fun k => vR j u (k.cast (cirArity_left_eq_right r a₀ b₀ i left right).symm)) -
          fun k => val j u (k.cast (by simp [cirArity])))) :
    PureNode r f a₀ b₀ i H_pg (.gate a he hd left right B) lf val := by
  rw [PureNode.eq_def]
  exact ⟨vL, vR, hL, hR, hS, hH⟩

private theorem pureNode_gate_elim {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} {r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit}
    {f : Leaves J₀ Z → Sector} {a₀ b₀ : ℕ} {i : Pool.Places T}
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} {H_pg : ℝ}
    {e : ℝ} {d : ℕ} {T_L T_R : Finset (Leaves J₀ Z)}
    {a : OAI.NumberTheory.Beal.Angle} {he : a.η ≤ e} {hd : Disjoint T_L T_R}
    {left : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) (d + 1) T_L a.left}
    {right : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) (d + 1) T_R a.right}
    {B : Bil K n}
    {lf : W.Val (fun _ => LeafSlice r a₀ b₀ i (unionCls T_L T_R))}
    {val : W.Val (fun _ => Fin (cirArity r a₀ b₀ i (.gate a he hd left right B)) → Local.FieldAt (r.ctx.v i))}
    (h : PureNode r f a₀ b₀ i H_pg (.gate a he hd left right B) lf val) :
    ∃ (vL : W.Val (fun _ => Fin (cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
      (vR : W.Val (fun _ => Fin (cirArity r a₀ b₀ i right) → Local.FieldAt (r.ctx.v i))),
      PureNode r f a₀ b₀ i H_pg left (fun j u l => lf j u ⟨l.1, mem_unionCls_left l.2⟩) vL ∧
      PureNode r f a₀ b₀ i H_pg right (fun j u l => lf j u ⟨l.1, mem_unionCls_right T_L l.2⟩) vR ∧
      Sample W a.mid (fun j u (k : Fin (2 * cirArity r a₀ b₀ i left)) =>
        val j u (k.cast (by simp [cirArity]))) ∧
      W.Has (mask a.all a.mid (levelTop H_pg d) (Fin (2 * cirArity r a₀ b₀ i left) → Local.FieldAt (r.ctx.v i)))
        (fun j u => convolve (vL j u)
          (fun k => vR j u (k.cast (cirArity_left_eq_right r a₀ b₀ i left right).symm)) -
            fun k => val j u (k.cast (by simp [cirArity]))) := by
  rw [PureNode.eq_def] at h
  exact h

/-- Recursive `fall` error sum of a `Circuit` at place `i : Pool.Places T`. -/
def cirFallSum {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (t : ℝ) :
    ∀ {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector} {T_s : Finset (Leaves J₀ Z)} {J : Sector},
      Circuit K (Leaves J₀ Z) n e portion I d T_s J → ℝ
  | _, _, _, _, _, .leaf _ _ _ _ => 0
  | _, d, _, _, _, .gate a _ _ left right _ =>
      cirFallSum r a₀ b₀ i t left + cirFallSum r a₀ b₀ i t right +
        fall a (cirArity r a₀ b₀ i left) (Local.FieldAt (r.ctx.v i)) (levelTop t d)

/-- Exponential prefactor (`* exp (-ℓ / 4)`) bounding `PureGate` stage errors for `C_sub`. -/
def cirPureErrCoeff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (H_pg : ℝ) :
    ∀ {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector} {T_s : Finset (Leaves J₀ Z)} {J : Sector},
      Circuit K (Leaves J₀ Z) n e portion I d T_s J → ℝ
  | _, _, _, _, _, .leaf _ _ _ _ => 0
  | _, d, _, _, _, .gate _ _ _ left right _ =>
      let m := cirArity r a₀ b₀ i left
      let _ := Local.finite (r.ctx.v i)
      cirPureErrCoeff r a₀ b₀ i H_pg left + cirPureErrCoeff r a₀ b₀ i H_pg right +
        levelTop H_pg d * ((2 * m : ℝ) * (Module.finrank ℚ K : ℝ)) *
          (2 * Real.log (Nat.card (Fin (2 * m) → Local.FieldAt (r.ctx.v i))) + 48)

/-- Packaged result of compiling `PureGate.realized_over` along a `Circuit`. -/
structure CirPureRes {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (s t H_pg ℓ_pg : ℝ)
    {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J) where
  X : Type
  [finX : Finite X]
  [neX : Nonempty X]
  A : Env X
  X₀ : Type
  [finX₀ : Finite X₀]
  [neX₀ : Nonempty X₀]
  A₀ : Env X₀
  stage : Shadow.Stage K A₀
  U : Read L.series (fun _ => A)
  pres : Presentation stage L s U
  π₀ : X → X₀
  x : X → Fin (cirArity r a₀ b₀ i C_sub) → Local.FieldAt (r.ctx.v i)
  isOver : pres.Over π₀
  typed : A.Typed J x
  tree : RingTree L (Local.FieldAt (r.ctx.v i)) U x J (levelTop t d) stage.base
    (cirFallSum r a₀ b₀ i t C_sub)
  leafIso : X₀ ≃ LeafSlice r a₀ b₀ i T_s
  isIso : A₀.IsIso (leafEnv r f a₀ b₀ i T_s) leafIso
  err_le : stage.err ≤ cirPureErrCoeff r a₀ b₀ i H_pg C_sub * Real.exp (-ℓ_pg / 4)
  sees : ∀ (W : World L.series) (z : W.Val (fun _ => X)), W.Sees U z →
    PureNode r f a₀ b₀ i H_pg C_sub (fun j u => leafIso (π₀ (z j u))) (fun j u => x (z j u))

attribute [instance] CirPureRes.finX CirPureRes.neX CirPureRes.finX₀ CirPureRes.neX₀

/-- Compile `PureGate.realized_over` inductively over any `Circuit`. -/
def cirCompilePure {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (s t H_pg ℓ_pg : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsH : s ≤ H_pg) (htH : t ≤ H_pg) (hℓ : 0 ≤ ℓ_pg) :
    ∀ {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J),
      CirPureRes r f a₀ b₀ i L s t H_pg ℓ_pg C_sub
  | _, d, _, J, .leaf l hw hi M => by
      obtain rfl : J = f l := (hi ⟨0, r.hn⟩).symm
      let F_i := Local.FieldAt (r.ctx.v i)
      let _ := Local.finite (r.ctx.v i)
      let m := Pool.Kit.extent l T n d_kit a₀ b₀ i
      exact
        { X := Fin m → F_i
          A := Env.atom (f l) (Fin m → F_i)
          X₀ := Fin m → F_i
          A₀ := Env.atom (f l) (Fin m → F_i)
          stage := Shadow.Stage.start K (Env.atom (f l) (Fin m → F_i))
          U := ⊥
          pres := Presentation.start L s (Env.atom (f l) (Fin m → F_i))
          π₀ := id
          x := id
          isOver := Presentation.start_over L s (Env.atom (f l) (Fin m → F_i))
          typed := fun _ _ h => h le_rfl
          tree := by
            rw [cirFallSum]
            change RingTree L F_i ⊥ id (f l) (levelTop t d) 0 0
            exact RingTree.seed (L := L) (F := F_i) (n := m)
              (f l) (levelTop t d) (Shadow.Runtime.level_nonneg ht d)
          leafIso := leafSliceSingletonEquiv r a₀ b₀ i l
          isIso := leafSliceSingleton_isIso r f a₀ b₀ i l
          err_le := by simp [cirPureErrCoeff, Shadow.Stage.start]
          sees := fun W z _ =>
            pureNode_leaf r f a₀ b₀ i H_pg hw hi M (fun j u => z j u) }
  | _, d, _, _, .gate (T := T_L) (U := T_R) a he hd left right B =>
      let F_i := Local.FieldAt (r.ctx.v i)
      let _ := Local.finite (r.ctx.v i)
      let lRes := cirCompilePure r f a₀ b₀ i L s t H_pg ℓ_pg hs ht hsH htH hℓ left
      let rRes := cirCompilePure r f a₀ b₀ i L s t H_pg ℓ_pg hs ht hsH htH hℓ right
      let mL := cirArity r a₀ b₀ i left
      let hm : cirArity r a₀ b₀ i right = mL := cirArity_left_eq_right r a₀ b₀ i left right
      let y' : rRes.X → Fin mL → F_i := fun u j => rRes.x u (j.cast hm.symm)
      let hy' : rRes.A.Typed a.right y' := fun u₁ u₂ h => by
        ext j
        exact congrFun (rRes.typed h) (j.cast hm.symm)
      let hlev_t : levelTop t (d + 1) = 3 * levelTop t d := by
        unfold levelTop
        rw [pow_succ']
        ring
      let hl_tree : RingTree L F_i lRes.U lRes.x a.left (3 * levelTop t d)
          lRes.stage.base (cirFallSum r a₀ b₀ i t left) :=
        hlev_t ▸ lRes.tree
      let hr_tree : RingTree L F_i rRes.U y' a.right (3 * levelTop t d)
          rRes.stage.base (cirFallSum r a₀ b₀ i t right) :=
        ringTree_cast (L := L) (F := F_i) hm (hlev_t ▸ rRes.tree)
      let g := fieldProjection (r.ctx.v i) (2 * mL)
      let hg := field_onto (r.ctx.v i) (2 * mL)
      let H_d := levelTop H_pg d
      have hH_d : 0 ≤ H_d := Shadow.Runtime.level_nonneg (hs.trans hsH) d
      have hlev_t_le : levelTop t d ≤ H_d := by
        dsimp [H_d, levelTop]
        exact mul_le_mul_of_nonneg_left htH (by positivity)
      have hs_le_d : s ≤ H_d := by
        dsimp [H_d, levelTop]
        calc s ≤ H_pg := hsH
          _ = 1 * H_pg := (one_mul _).symm
          _ ≤ 3 ^ d * H_pg := mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) (hs.trans hsH)
      let hEx := PureGate.realized_over g hg lRes.typed hy' hH_d hℓ
        lRes.pres rRes.pres lRes.isOver rRes.isOver
        (Shadow.Runtime.level_nonneg ht d) hlev_t_le hs hs_le_d hl_tree hr_tree
      let st := PureGate.stage g hg lRes.typed hy' hH_d hℓ
      let leafIso : lRes.X₀ × rRes.X₀ ≃ LeafSlice r a₀ b₀ i (unionCls T_L _) :=
        (lRes.leafIso.prodCongr rRes.leafIso).trans
          (leafSliceUnionEquiv (d_eq := fun a b => Classical.propDecidable (a = b)) r a₀ b₀ i hd)
      { X := st.Y
        A := st.env
        X₀ := lRes.X₀ × rRes.X₀
        A₀ := lRes.A₀.prod rRes.A₀
        stage := hEx.choose
        U := background st lRes.U rRes.U
        pres := hEx.choose_spec.choose
        π₀ := Prod.map lRes.π₀ rRes.π₀ ∘ st.proj
        x := PureGate.readout g hg lRes.typed hy' hH_d hℓ
        isOver := hEx.choose_spec.choose_spec.1
        typed := PureGate.readout_typed g hg lRes.typed hy' hH_d hℓ
        tree := by
          rw [cirFallSum]
          exact hEx.choose_spec.choose_spec.2.1
        leafIso := leafIso
        isIso := by
          have hprod : (lRes.A₀.prod rRes.A₀).IsIso
              ((leafEnv r f a₀ b₀ i T_L).prod (leafEnv r f a₀ b₀ i _))
              (lRes.leafIso.prodCongr rRes.leafIso) := by
            intro J' u v
            exact and_congr (lRes.isIso J' u.1 v.1) (rRes.isIso J' u.2 v.2)
          exact hprod.trans (leafSliceUnion_isIso (d_eq := fun a b => Classical.propDecidable (a = b)) r f a₀ b₀ i hd)
        err_le := by
          have herr_eq := hEx.choose_spec.choose_spec.2.2.2
          have hst_err : st.err ≤
              (levelTop H_pg d * ((2 * mL : ℝ) * (Module.finrank ℚ K : ℝ)) *
                (2 * Real.log (Nat.card (Fin (2 * mL) → F_i)) + 48)) * Real.exp (-ℓ_pg / 4) := by
            have h1 := pureGateStage_err_le g hg lRes.typed hy' hH_d hℓ
            unfold Shadow.rate at h1
            simpa [H_d, F_i] using h1
          rw [herr_eq]
          have hsum := add_le_add hst_err (add_le_add rRes.err_le lRes.err_le)
          refine hsum.trans_eq ?_
          simp only [cirPureErrCoeff, F_i, mL]
          ring
        sees := fun W z hz => by
          obtain ⟨hUL, hUR, hSamp, hHas⟩ := read_field_gate
            (PureGate.readout_typed g hg lRes.typed hy' hH_d hℓ)
            (PureGate.fragment g hg lRes.typed hy' hH_d hℓ L le_rfl) hz
          have hsL := lRes.sees W _ hUL
          have hsR := rRes.sees W _ hUR
          have hS_cast : Sample W a.mid
              (fun j u (k : Fin (2 * mL)) =>
                (PureGate.readout g hg lRes.typed hy' hH_d hℓ (z j u))
                  (k.cast (by simp [cirArity, mL] :
                    2 * mL = cirArity r a₀ b₀ i (.gate a he hd left right B)))) := hSamp
          have hH_cast : W.Has
              (mask a.all a.mid (levelTop H_pg d) (Fin (2 * mL) → F_i))
              (fun j u => convolve (lRes.x (st.proj (z j u)).1)
                (fun k => rRes.x (st.proj (z j u)).2 (k.cast hm.symm)) -
                  fun k => (PureGate.readout g hg lRes.typed hy' hH_d hℓ (z j u))
                    (k.cast (by simp [cirArity, mL] :
                      2 * mL = cirArity r a₀ b₀ i (.gate a he hd left right B)))) := hHas
          refine pureNode_gate r f a₀ b₀ i H_pg
            (fun j u => lRes.x (st.proj (z j u)).1) (fun j u => rRes.x (st.proj (z j u)).2)
            ?_ ?_ hS_cast hH_cast
          · have hEq : (fun j u => lRes.leafIso (lRes.π₀ (st.proj (z j u)).1)) =
                (fun j u (l : ↥T_L) => leafIso (Prod.map lRes.π₀ rRes.π₀ (st.proj (z j u)))
                  ⟨l.1, mem_unionCls_left l.2⟩) := by
              ext j u ⟨l', hl'⟩ k
              simp [leafIso, leafSliceUnionEquiv, hl']
            exact hEq ▸ hsL
          · have hEq : (fun j u => rRes.leafIso (rRes.π₀ (st.proj (z j u)).2)) =
                (fun j u (l : ↥T_R) => leafIso (Prod.map lRes.π₀ rRes.π₀ (st.proj (z j u)))
                  ⟨l.1, mem_unionCls_right T_L l.2⟩) := by
              ext j u ⟨l', hl'⟩ k
              have hnot : l' ∉ T_L := fun hmem => Finset.disjoint_left.mp hd hmem hl'
              simp [leafIso, leafSliceUnionEquiv, hnot]
            exact hEq ▸ hsR }

/-- Canonical tuple index type mirroring `Chart.D` along a `Circuit`. -/
def cirTupleD {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (_r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector},
      Circuit K (Leaves J₀ Z) n e portion I d T_s J → Type
  | _, _, _, .leaf l _ _ _ => Option (Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i))
  | _, _, _, .gate _ _ _ left right _ => cirTupleD _r a₀ b₀ i left × cirTupleD _r a₀ b₀ i right

instance cirTupleD_fintype {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector} :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J),
      Fintype (cirTupleD r a₀ b₀ i C)
  | _, _, _, .leaf l _ _ _ => by
      change Fintype (Option (Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i)))
      exact inferInstance
  | _, _, _, .gate _ _ _ left right _ => by
      haveI := cirTupleD_fintype r a₀ b₀ i left
      haveI := cirTupleD_fintype r a₀ b₀ i right
      change Fintype (cirTupleD r a₀ b₀ i left × cirTupleD r a₀ b₀ i right)
      exact inferInstance

/-- Recursive witness of `Terms.Gate` and `Sample` on `cirTupleD` along a `Circuit`. -/
def TupleNode {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_ring : ℝ) :
    ∀ {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion I d T_s J),
      W.Val (fun _ => MultiLeafInput r a₀ b₀) →
      W.Val (fun _ => cirTupleD r a₀ b₀ i C_sub →
        (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)) → Prop
  | _, _, _, _, _, .leaf l _ _ _, sym, val =>
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      val = fun j u => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i)
        (Pool.Kit.extent l T n d_kit a₀ b₀ i) (r.value l a₀ b₀ i (sym j u l))
  | _, d, _, _, _, .gate a _ _ left right _, sym, val =>
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      ∃ (vL : W.Val (fun _ => cirTupleD r a₀ b₀ i left →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
        (vR : W.Val (fun _ => cirTupleD r a₀ b₀ i right →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i))),
        TupleNode r a₀ b₀ i H_ring left sym vL ∧
        TupleNode r a₀ b₀ i H_ring right sym vR ∧
        Sample W a.mid val ∧
        Terms.Gate W a vL vR val (levelTop H_ring d)


private theorem tupleNode_leaf {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_ring : ℝ)
    {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector} {J : Sector}
    {l : Leaves J₀ Z} (hw : portion l = 1 / (2 : ℝ) ^ d)
    (hi : ∀ k : Fin n, I l k = J) (M : Fin n → Vec K n)
    (sym : W.Val (fun _ => MultiLeafInput r a₀ b₀)) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let _ := Local.finite (r.ctx.v i)
    TupleNode r a₀ b₀ i H_ring (.leaf (e := e) (J := J) l hw hi M) sym
      (fun j u => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i)
        (Pool.Kit.extent l T n d_kit a₀ b₀ i) (r.value l a₀ b₀ i (sym j u l))) := by
  have _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
  have _ := Local.finite (r.ctx.v i)
  have _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
  have h0 : ∀ (val : W.Val (fun _ => cirTupleD r a₀ b₀ i (.leaf (e := e) (J := J) l hw hi M) →
        (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i))),
      (∀ j u (k : Option (Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i))),
        val j u k = (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i)
          (Pool.Kit.extent l T n d_kit a₀ b₀ i) (r.value l a₀ b₀ i (sym j u l)) k) →
      TupleNode r a₀ b₀ i H_ring (.leaf (e := e) (J := J) l hw hi M) sym val := by
    intro val hval
    rw [TupleNode.eq_def]
    dsimp only
    funext j u k
    exact hval j u k
  exact h0 _ (fun _ _ _ => rfl)

private theorem tupleNode_gate {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} (H_ring : ℝ)
    {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector}
    {T_L T_R : Finset (Leaves J₀ Z)}
    {a : OAI.NumberTheory.Beal.Angle} {he : a.η ≤ e} {hd : Disjoint T_L T_R}
    {left : Circuit K (Leaves J₀ Z) n e portion I (d + 1) T_L a.left}
    {right : Circuit K (Leaves J₀ Z) n e portion I (d + 1) T_R a.right}
    {B : Bil K n}
    {sym : W.Val (fun _ => MultiLeafInput r a₀ b₀)}
    {val : W.Val (fun _ => cirTupleD r a₀ b₀ i (.gate a he hd left right B) →
      (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i))}
    (vL : W.Val (fun _ => cirTupleD r a₀ b₀ i left → (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
    (vR : W.Val (fun _ => cirTupleD r a₀ b₀ i right → (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
    (hL : TupleNode r a₀ b₀ i H_ring left sym vL)
    (hR : TupleNode r a₀ b₀ i H_ring right sym vR)
    (hS : Sample W a.mid val)
    (hG : let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      Terms.Gate W a vL vR val (levelTop H_ring d)) :
    TupleNode r a₀ b₀ i H_ring (.gate a he hd left right B) sym val := by
  rw [TupleNode.eq_def]
  exact ⟨vL, vR, hL, hR, hS, hG⟩

private theorem tupleNode_gate_elim {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} {r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit}
    {a₀ b₀ : ℕ} {i : Pool.Places T}
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series} {H_ring : ℝ}
    {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector}
    {T_L T_R : Finset (Leaves J₀ Z)}
    {a : OAI.NumberTheory.Beal.Angle} {he : a.η ≤ e} {hd : Disjoint T_L T_R}
    {left : Circuit K (Leaves J₀ Z) n e portion I (d + 1) T_L a.left}
    {right : Circuit K (Leaves J₀ Z) n e portion I (d + 1) T_R a.right}
    {B : Bil K n}
    {sym : W.Val (fun _ => MultiLeafInput r a₀ b₀)}
    {val : W.Val (fun _ => cirTupleD r a₀ b₀ i (.gate a he hd left right B) →
      (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i))}
    (h : TupleNode r a₀ b₀ i H_ring (.gate a he hd left right B) sym val) :
    let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    let _ := Local.finite (r.ctx.v i)
    let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
    ∃ (vL : W.Val (fun _ => cirTupleD r a₀ b₀ i left → (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
      (vR : W.Val (fun _ => cirTupleD r a₀ b₀ i right → (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i))),
      TupleNode r a₀ b₀ i H_ring left sym vL ∧
      TupleNode r a₀ b₀ i H_ring right sym vR ∧
      Sample W a.mid val ∧
      Terms.Gate W a vL vR val (levelTop H_ring d) := by
  rw [TupleNode.eq_def] at h
  exact h

/-- Exponential prefactor (`* exp (-ℓ / 4)`) bounding `Compact.stage` errors for `C_sub`. -/
def cirTupleErrCoeff {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (H_ring : ℝ) :
    ∀ {e : ℝ} {d : ℕ} {I : Leaves J₀ Z → Fin n → Sector} {T_s : Finset (Leaves J₀ Z)} {J : Sector},
      Circuit K (Leaves J₀ Z) n e portion I d T_s J → ℝ
  | _, _, _, _, _, .leaf _ _ _ _ => 0
  | _, d, _, _, _, .gate _ _ _ left right _ =>
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      let m := Fintype.card (cirTupleD r a₀ b₀ i left × cirTupleD r a₀ b₀ i right) * n
      let R_trunc := (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)
      let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      cirTupleErrCoeff r a₀ b₀ i H_ring left + cirTupleErrCoeff r a₀ b₀ i H_ring right +
        levelTop H_ring d * ((m : ℝ) * (Module.finrank ℚ K : ℝ)) *
          (2 * (Fintype.card (cirTupleD r a₀ b₀ i left × cirTupleD r a₀ b₀ i right) *
            Real.log (Nat.card R_trunc)) + 48)

/-- Packaged extension of `R_in` carrying `Compact.stage` tuple evaluations for `C_sub`. -/
structure CirTupleExt {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {X_in : Type} [Finite X_in] [Nonempty X_in] {A_in : Env X_in}
    (R_in : Shadow.Stage K A_in) (leafSym : R_in.Y → MultiLeafInput r a₀ b₀)
    (s H_ring ℓ_ring : ℝ) {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J) where
  ext : Shadow.Stage K R_in.env
  portable : Carry.Portable ext s
  val : ext.Y → cirTupleD r a₀ b₀ i C_sub →
    (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)
  typed : ext.env.Typed J val
  err_le : ext.err ≤ cirTupleErrCoeff r a₀ b₀ i H_ring C_sub * Real.exp (-ℓ_ring / 4)
  sees : ∀ {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (W : World L.series)
      (z : W.Val (fun _ => ext.Y)),
    W.Sees (ext.aux.read L) z →
    TupleNode r a₀ b₀ i H_ring C_sub (fun j u => leafSym (ext.proj (z j u))) (fun j u => val (z j u))

/-- Build `CirTupleExt` inductively using `Compact.stage` (`ScalarFrameCarryCompact.lean`). -/
def cirCompileTuple {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (i : Pool.Places T)
    {X_in : Type} [Finite X_in] [Nonempty X_in] {A_in : Env X_in}
    (R_in : Shadow.Stage K A_in) (leafSym : R_in.Y → MultiLeafInput r a₀ b₀)
    (hl : ∀ l : Leaves J₀ Z, R_in.env.Typed (f l) (fun y => leafSym y l))
    (s H_ring ℓ_ring : ℝ) (hs : 0 ≤ s) (hsH : s ≤ H_ring) (hℓ : 0 ≤ ℓ_ring) :
    ∀ {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J),
      CirTupleExt r f a₀ b₀ i R_in leafSym s H_ring ℓ_ring C_sub
  | _, _, _, J, .leaf l hw hi M => by
      obtain rfl : J = f l := (hi ⟨0, r.hn⟩).symm
      haveI := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      haveI := Local.finite (r.ctx.v i)
      haveI := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      let ext := Shadow.Stage.start K R_in.env
      exact
        { ext := ext
          portable := Carry.Portable.start K R_in.env s
          val := fun y => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i)
            (Pool.Kit.extent l T n d_kit a₀ b₀ i) (r.value l a₀ b₀ i (leafSym (ext.proj y) l))
          typed := fun y₁ y₂ h => by
            have hsym : leafSym (ext.proj y₁) l = leafSym (ext.proj y₂) l :=
              hl l (ext.loc h)
            exact congrArg (fun sym => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i)
              (Pool.Kit.extent l T n d_kit a₀ b₀ i) (r.value l a₀ b₀ i sym)) hsym
          err_le := by
            rw [cirTupleErrCoeff]
            dsimp only [ext, Shadow.Stage.start]
            simp
          sees := fun _ _ z _ => tupleNode_leaf r a₀ b₀ i H_ring hw hi M (fun j u => leafSym (ext.proj (z j u))) }
  | _, d, _, _, .gate a _ _ left right _ =>
      let lRes := cirCompileTuple r f a₀ b₀ i R_in leafSym hl s H_ring ℓ_ring hs hsH hℓ left
      let hl' : ∀ l : Leaves J₀ Z,
          (R_in.join lRes.ext).env.Typed (f l) (fun y => leafSym (lRes.ext.proj y) l) :=
        fun l => (hl l).comp lRes.ext.loc
      let rRes := cirCompileTuple r f a₀ b₀ i (R_in.join lRes.ext)
        (fun y => leafSym (lRes.ext.proj y)) hl' s H_ring ℓ_ring hs hsH hℓ right
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      let _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      let _ : NeZero n := ⟨r.hn.ne'⟩
      let extLR : Shadow.Stage K R_in.env := lRes.ext.join rRes.ext
      let valL : extLR.Y → cirTupleD r a₀ b₀ i left →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i) :=
        fun y => lRes.val (rRes.ext.proj y)
      let valR : extLR.Y → cirTupleD r a₀ b₀ i right →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i) :=
        rRes.val
      have hvalL : extLR.env.Typed a.left valL := lRes.typed.comp rRes.ext.loc
      have hvalR : extLR.env.Typed a.right valR := rRes.typed
      let D_prod := cirTupleD r a₀ b₀ i left × cirTupleD r a₀ b₀ i right
      let f_pack := Bundle.replicate D_prod ((r.site i).extraction (poolKit_fullExtent r a₀ b₀ i))
      let hf_pack := (r.site i).onto_pack (poolKit_fullExtent r a₀ b₀ i) D_prod
      let H_d := levelTop H_ring d
      have hH_d : 0 ≤ H_d := Shadow.Runtime.level_nonneg (hs.trans hsH) d
      have hs_le_d : s ≤ H_d := by
        dsimp [H_d, levelTop]
        calc s ≤ H_ring := hsH
          _ = 1 * H_ring := (one_mul _).symm
          _ ≤ 3 ^ d * H_ring := mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) (hs.trans hsH)
      let st := Compact.stage (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR hH_d hℓ
      let ext := extLR.join st
      { ext := ext
        portable := (lRes.portable.join rRes.portable).join
          (Carry.Portable.box (RingOfIntegers.basis K) (Compact.valid f_pack hf_pack hvalL hvalR)
            (fun _ => radius (RingOfIntegers.basis K) (Compact.inputs f_pack hf_pack valL valR))
            ℓ_ring hH_d (radius_nonneg ..) hℓ (fun _ => radius_nonneg ..) (fun _ => le_rfl)
            (Shadow.fits (RingOfIntegers.basis K) (Compact.inputs f_pack hf_pack valL valR))
            hs hs_le_d)
        val := Compact.result (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR hH_d hℓ
        typed := Compact.result_typed (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR hH_d hℓ
        err_le := by
          have hcomp := Compact.error f_pack hf_pack hvalL hvalR hH_d hℓ
          unfold Shadow.rate at hcomp
          change st.err + (rRes.ext.err + lRes.ext.err) ≤ _
          have hsum := add_le_add hcomp (add_le_add rRes.err_le lRes.err_le)
          refine hsum.trans_eq ?_
          simp only [cirTupleErrCoeff, H_d, D_prod]
          ring
        sees := fun L W z hz => by
          obtain ⟨hLR, hSt⟩ := (sees_steps extLR st).mp hz
          obtain ⟨hL, hR⟩ := (sees_steps lRes.ext rRes.ext).mp hLR
          have hsL := lRes.sees L W _ hL
          have hsR := rRes.sees L W _ hR
          have hGate := Compact.read (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR
            hH_d hℓ L W z hSt
          have hSamp : Sample W a.mid (fun j u =>
              Compact.result (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR hH_d hℓ (z j u)) :=
            ⟨hz.assigns.typed (.of_forall fun _ =>
                Compact.result_typed (RingOfIntegers.basis K) f_pack hf_pack hvalL hvalR hH_d hℓ),
              hz.assigns.zero.map _⟩
          exact tupleNode_gate r a₀ b₀ i H_ring
            (fun j u => valL (st.proj (z j u))) (fun j u => valR (st.proj (z j u)))
            hsL hsR hSamp hGate }


/-! ### Part 3b: `cirTupleFold`, `cirBuildChart`, `cirBuildRising`, `multiLeaf_goodOpening`, `multiLeaf_initial_net` -/

private theorem exists_exp_neg_div_four_le (A ε : ℝ) (hε : 0 < ε) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ A * Real.exp (-ℓ / 4) ≤ ε := by
  by_cases hA : A ≤ 0
  · exact ⟨0, le_rfl, (mul_nonpos_of_nonpos_of_nonneg hA (Real.exp_pos _).le).trans hε.le⟩
  · have hAp : 0 < A := lt_of_not_ge hA
    refine ⟨4 * max 0 (Real.log (A / ε)), by positivity, ?_⟩
    have hle : -(4 * max 0 (Real.log (A / ε))) / 4 ≤ -Real.log (A / ε) := by
      linarith [le_max_right (0 : ℝ) (Real.log (A / ε))]
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_neg, Real.exp_log (div_pos hAp hε), inv_div] at hexp
    calc
      A * Real.exp (-(4 * max 0 (Real.log (A / ε))) / 4)
          ≤ A * (ε / A) := mul_le_mul_of_nonneg_left hexp hAp.le
      _ = ε := mul_div_cancel₀ ε hAp.ne'

private theorem circuitMaxDepth_left_le {K P : Type} [Field K] {n : ℕ} {e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T U : Finset P} {a : OAI.NumberTheory.Beal.Angle}
    {he : a.η ≤ e} {hd : Disjoint T U}
    (left : Circuit K P n e w I (d + 1) T a.left)
    (right : Circuit K P n e w I (d + 1) U a.right) (B : Bil K n) :
    circuitMaxDepth left ≤ circuitMaxDepth (.gate a he hd left right B) := by
  simp only [circuitMaxDepth, le_max_iff]
  exact Or.inl le_rfl

private theorem circuitMaxDepth_right_le {K P : Type} [Field K] {n : ℕ} {e : ℝ} {w : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T U : Finset P} {a : OAI.NumberTheory.Beal.Angle}
    {he : a.η ≤ e} {hd : Disjoint T U}
    (left : Circuit K P n e w I (d + 1) T a.left)
    (right : Circuit K P n e w I (d + 1) U a.right) (B : Bil K n) :
    circuitMaxDepth right ≤ circuitMaxDepth (.gate a he hd left right B) := by
  simp only [circuitMaxDepth, le_max_iff]
  exact Or.inr le_rfl

private theorem implant_leaf {K P : Type} [Field K] {n : ℕ} [NeZero n]
    {e : ℝ} {w : P → ℝ} {I : P → Fin n → Sector} (M : P → MatrixAt K n) (δ : 𝓞 K)
    {d : ℕ} {J : Sector} (l : P) (hw : w l = 1 / (2 : ℝ) ^ d)
    (hi : ∀ i, I l i = J) (Z : Fin n → Vec K n) :
    implant M δ (.leaf (e := e) l hw hi Z) = .leaf l hw hi (rows (M l)) := rfl

private theorem implant_gate {K P : Type} [Field K] {n : ℕ} [NeZero n]
    {e : ℝ} {w : P → ℝ} {I : P → Fin n → Sector} (M : P → MatrixAt K n) (δ : 𝓞 K)
    {d : ℕ} {T U : Finset P} (a : OAI.NumberTheory.Beal.Angle) (he : a.η ≤ e)
    (hd : Disjoint T U) (left : Circuit K P n e w I (d + 1) T a.left)
    (right : Circuit K P n e w I (d + 1) U a.right) (B : Bil K n) :
    implant M δ (.gate a he hd left right B) =
      .gate a he hd (implant M δ left) (implant M δ right) (Polynomial.residue n δ) := rfl

@[simp] theorem circuitMaxDepth_implant {K P : Type} [Field K] {n : ℕ} [NeZero n]
    {e : ℝ} {w : P → ℝ} {I : P → Fin n → Sector} (M : P → MatrixAt K n) (δ : 𝓞 K) :
    ∀ {d : ℕ} {T : Finset P} {J : Sector} (C : Circuit K P n e w I d T J),
      circuitMaxDepth (implant M δ C) = circuitMaxDepth C
  | _, _, _, .leaf _ _ _ _ => rfl
  | _, _, _, .gate a he hd left right B => by
      rw [implant_gate]
      simp only [circuitMaxDepth, circuitMaxDepth_implant M δ left,
        circuitMaxDepth_implant M δ right]

@[simp] theorem cirArity_implant {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} [NeZero n] {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (M : Leaves J₀ Z → MatrixAt K n) (δ : 𝓞 K) :
    ∀ {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector}
      {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J),
      cirArity r a₀ b₀ i (implant M δ C) = cirArity r a₀ b₀ i C
  | _, _, _, _, _, .leaf _ _ _ _ => rfl
  | _, _, _, _, _, .gate a he hd left right B => by
      rw [implant_gate]
      simp only [cirArity, cirArity_implant r a₀ b₀ i M δ left]

@[simp] theorem cirFallSum_implant {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} [NeZero n] {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (i : Pool.Places T) (t : ℝ) (M : Leaves J₀ Z → MatrixAt K n) (δ : 𝓞 K) :
    ∀ {e : ℝ} {I : Leaves J₀ Z → Fin n → Sector}
      {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
      (C : Circuit K (Leaves J₀ Z) n e portion I d T_s J),
      cirFallSum r a₀ b₀ i t (implant M δ C) = cirFallSum r a₀ b₀ i t C
  | _, _, _, _, _, .leaf l hw hi Z => by
      rw [implant_leaf]
      simp [cirFallSum]
  | _, _, _, _, _, .gate a he hd left right B => by
      rw [implant_gate]
      simp only [cirFallSum, cirFallSum_implant r a₀ b₀ i t M δ left,
        cirFallSum_implant r a₀ b₀ i t M δ right, cirArity_implant r a₀ b₀ i M δ left]

/-- Fold of `CirTupleExt` across a finite subset `S ⊆ Pool.Places T` over a base environment `A_in`. -/
structure CirTupleFold {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ)
    {X_in : Type} [Finite X_in] [Nonempty X_in] (A_in : Env X_in)
    (leafSym : X_in → MultiLeafInput r a₀ b₀)
    (s H_ring ℓ_ring : ℝ)
    {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J)
    (S : Finset (Pool.Places T)) where
  R : Shadow.Stage K A_in
  portable : Carry.Portable R s
  val : ∀ i ∈ S, R.Y → cirTupleD r a₀ b₀ i C_sub →
    (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)
  typed : ∀ (i : Pool.Places T) (hi : i ∈ S), R.env.Typed J (val i hi)
  err_le : R.err ≤ (∑ i ∈ S, cirTupleErrCoeff r a₀ b₀ i H_ring C_sub) * Real.exp (-ℓ_ring / 4)
  sees : ∀ {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (W : World L.series)
      (z : W.Val (fun _ => R.Y)),
    W.Sees (R.aux.read L) z →
    ∀ (i : Pool.Places T) (hi : i ∈ S),
      TupleNode r a₀ b₀ i H_ring C_sub
        (fun j u => leafSym (R.proj (z j u))) (fun j u => val i hi (z j u))

private def cirTupleFoldList {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ)
    {X_in : Type} [Finite X_in] [Nonempty X_in] (A_in : Env X_in)
    (leafSym : X_in → MultiLeafInput r a₀ b₀)
    (hl : ∀ l : Leaves J₀ Z, A_in.Typed (f l) (fun y => leafSym y l))
    (s H_ring ℓ_ring : ℝ) (hs : 0 ≤ s) (hsH : s ≤ H_ring) (hℓ : 0 ≤ ℓ_ring)
    {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J) :
    ∀ (L : List (Pool.Places T)), L.Nodup →
      CirTupleFold r f a₀ b₀ A_in leafSym s H_ring ℓ_ring C_sub L.toFinset
  | [], _ =>
      { R := Shadow.Stage.start K A_in
        portable := Carry.Portable.start K A_in s
        val := fun _ h => by exfalso; simp at h
        typed := fun _ h => by exfalso; simp at h
        err_le := by
          simp [Shadow.Stage.start]
        sees := fun _ _ _ _ _ h => by exfalso; simp at h }
  | i :: L, hnd => by
      obtain ⟨hiL, hndL⟩ := List.nodup_cons.mp hnd
      have hi : i ∉ L.toFinset := by simpa [List.mem_toFinset] using hiL
      let ih := cirTupleFoldList r f a₀ b₀ A_in leafSym hl s H_ring ℓ_ring hs hsH hℓ C_sub L hndL
      have hl' : ∀ l : Leaves J₀ Z, ih.R.env.Typed (f l) (fun y => leafSym (ih.R.proj y) l) :=
        fun l => (hl l).comp ih.R.loc
      let step := cirCompileTuple r f a₀ b₀ i ih.R (fun y => leafSym (ih.R.proj y)) hl'
        s H_ring ℓ_ring hs hsH hℓ C_sub
      let R' := ih.R.join step.ext
      have hfin : (i :: L).toFinset = insert i L.toFinset := List.toFinset_cons
      refine hfin ▸ ?_
      exact
        { R := R'
          portable := ih.portable.join step.portable
          val := fun j hj =>
            if hji : j = i then fun y => hji ▸ step.val y
            else fun y => ih.val j ((Finset.mem_insert.mp hj).resolve_left hji) (step.ext.proj y)
          typed := fun j hj => by
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceDIte]
              exact step.typed
            · simp only [hji, ↓reduceDIte]
              have hjS : j ∈ L.toFinset := (Finset.mem_insert.mp hj).resolve_left hji
              exact (ih.typed j hjS).comp step.ext.loc
          err_le := by
            change step.ext.err + ih.R.err ≤ _
            rw [Finset.sum_insert hi, add_mul]
            exact add_le_add step.err_le ih.err_le
          sees := fun L' W z hz j hj => by
            obtain ⟨hz_ih, hz_step⟩ := (sees_steps ih.R step.ext).mp hz
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceDIte]
              exact step.sees L' W z hz_step
            · simp only [hji, ↓reduceDIte]
              have hjS : j ∈ L.toFinset := (Finset.mem_insert.mp hj).resolve_left hji
              exact ih.sees L' W (fun u v => step.ext.proj (z u v)) hz_ih j hjS }

/-- Sequential fold of `cirCompileTuple` over all `i ∈ S`. -/
def cirTupleFold {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ)
    {X_in : Type} [Finite X_in] [Nonempty X_in] (A_in : Env X_in)
    (leafSym : X_in → MultiLeafInput r a₀ b₀)
    (hl : ∀ l : Leaves J₀ Z, A_in.Typed (f l) (fun y => leafSym y l))
    (s H_ring ℓ_ring : ℝ) (hs : 0 ≤ s) (hsH : s ≤ H_ring) (hℓ : 0 ≤ ℓ_ring)
    {e : ℝ} {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J : Sector}
    (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J)
    (S : Finset (Pool.Places T)) :
    CirTupleFold r f a₀ b₀ A_in leafSym s H_ring ℓ_ring C_sub S :=
  S.toList_toFinset ▸ cirTupleFoldList r f a₀ b₀ A_in leafSym hl s H_ring ℓ_ring hs hsH hℓ C_sub
    S.toList S.nodup_toList

private def chartCast {K P R F : Type} [Field K] [NumberField K] [CommRing R] [Field F]
    [Finite F] [IsDomain R] {n N : ℕ} {hN : 0 < N} {e h : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {M : P → MatrixAt K n} {A : Model K n δ R F} {x : P → Data W K n} {g : Gradient}
    {C : Circuit K P n e weight I d T J} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ch : Model.Chart M A x h g N hN C m₁) :
    Model.Chart M A x h g N hN C m₂ := by
  subst hm
  exact ch

private theorem chartCast_D {K P R F : Type} [Field K] [NumberField K] [CommRing R] [Field F]
    [Finite F] [IsDomain R] {n N : ℕ} {hN : 0 < N} {e h : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {M : P → MatrixAt K n} {A : Model K n δ R F} {x : P → Data W K n} {g : Gradient}
    {C : Circuit K P n e weight I d T J} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ch : Model.Chart M A x h g N hN C m₁) :
    (chartCast hm ch).D = ch.D := by
  subst hm
  rfl

private theorem chartCast_tuple {K P R F : Type} [Field K] [NumberField K] [CommRing R] [Field F]
    [Finite F] [IsDomain R] {n N : ℕ} {hN : 0 < N} {e h : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {M : P → MatrixAt K n} {A : Model K n δ R F} {x : P → Data W K n} {g : Gradient}
    {C : Circuit K P n e weight I d T J} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ch : Model.Chart M A x h g N hN C m₁) (j : L.ι) (u : W.Ω) (d' : (chartCast hm ch).D) :
    (chartCast hm ch).tuple j u d' = ch.tuple j u (cast (chartCast_D hm ch) d') := by
  subst hm
  rfl

private theorem chartCast_pure {K P R F : Type} [Field K] [NumberField K] [CommRing R] [Field F]
    [Finite F] [IsDomain R] {n N : ℕ} {hN : 0 < N} {e h : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {M : P → MatrixAt K n} {A : Model K n δ R F} {x : P → Data W K n} {g : Gradient}
    {C : Circuit K P n e weight I d T J} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (ch : Model.Chart M A x h g N hN C m₁) (j : L.ι) (u : W.Ω) (k : Fin m₂) :
    (chartCast hm ch).pure j u k = ch.pure j u (k.cast hm.symm) := by
  subst hm
  rfl


private theorem cirBuildChart_pack {K P R F : Type} [Field K] [NumberField K] [CommRing R] [Field F]
    [Finite F] [IsDomain R] {n N : ℕ} {hN : 0 < N} {e h : ℝ} {weight : P → ℝ}
    {I : P → Fin n → Sector} {d : ℕ} {T : Finset P} {J : Sector}
    {δ : 𝓞 K} {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
    {M : P → MatrixAt K n} {A : Model K n δ R F} {x : P → Data W K n} {g : Gradient}
    {C : Circuit K P n e weight I d T J} {m : ℕ} {D₀ : Type}
    {v_tuple : W.Val (fun _ => D₀ → A.s.Trunc N)} {v_pure : W.Val (fun _ => Fin m → F)}
    (ch : Model.Chart M A x h g N hN C m)
    (eD : D₀ ≃ ch.D)
    (ht : ∀ j u (d' : ch.D), ch.tuple j u d' = v_tuple j u (eD.symm d'))
    (hp : ch.pure = v_pure) :
    ∃ (ch' : Model.Chart M A x h g N hN C m) (eD' : D₀ ≃ ch'.D),
      (∀ j u (d' : ch'.D), ch'.tuple j u d' = v_tuple j u (eD'.symm d')) ∧ ch'.pure = v_pure :=
  ⟨ch, eD, ht, hp⟩

private theorem cirBuildChart {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series}
    (H_f : ℝ) (hHf : 0 ≤ H_f) (g_use : Gradient)
    (hN : 0 < poolKit_fullExtent r a₀ b₀ i)
    (sym : W.Val (fun _ => MultiLeafInput r a₀ b₀))
    (ht_sym : ∀ l, W.Typed (f l) (fun j u => sym j u l))
    (h0_sym : ∀ l, W.At 0 (fun j u => sym j u l))
    (hg_base : g_use.base ≤ H_f)
    (hg_span : g_use.step * (poolKit_fullExtent r a₀ b₀ i : ℝ) = g_use.span)
    (hg_bonus : ∀ i' : Pool.Places T,
      g_use.bonus ≤ g_use.span / (poolKit_fullExtent r a₀ b₀ i' : ℝ))
    {e : ℝ}
    (hθ : ∀ {a : OAI.NumberTheory.Beal.Angle}, a.η ≤ e → a.η / 2 * g_use.span ≤ g_use.slack)
    (h_at : ∀ (l : Leaves J₀ Z) (d' : ℕ), portion l = 1 / (2 : ℝ) ^ d' →
      ∀ (i' : Pool.Places T) (j : Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i')),
        W.At (Cone.up (g_use.base -
            (g_use.span / (poolKit_fullExtent r a₀ b₀ i' : ℝ)) * 2 ^ d' * j.val))
          (fun z w' => r.digits l a₀ b₀ (sym z w' l) i' j)) :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J_sub : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J_sub),
      circuitMaxDepth C_sub ≤ g_use.depth →
      ∀ (v_tuple : W.Val (fun _ => cirTupleD r a₀ b₀ i C_sub →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
        (lf_pure : W.Val (fun _ => LeafSlice r a₀ b₀ i T_s))
        (v_pure : W.Val (fun _ => Fin (cirArity r a₀ b₀ i C_sub) → Local.FieldAt (r.ctx.v i))),
      TupleNode r a₀ b₀ i H_f C_sub sym v_tuple →
      (∀ j u (l' : ↥T_s), lf_pure j u l' = r.digits l'.1 a₀ b₀ (sym j u l'.1) i) →
      PureNode r f a₀ b₀ i H_f C_sub lf_pure v_pure →
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      ∃ (ch : Model.Chart r.matrix (r.site i) (fun l j u => r.signal l a₀ b₀ (sym j u l))
          H_f g_use (poolKit_fullExtent r a₀ b₀ i) hN C_sub (cirArity r a₀ b₀ i C_sub))
        (eD : cirTupleD r a₀ b₀ i C_sub ≃ ch.D),
        (∀ j u (d' : ch.D), ch.tuple j u d' = v_tuple j u (eD.symm d')) ∧
        ch.pure = v_pure
  | d, _, J_sub, .leaf l hw hi M_leaf, hd_sub, v_tuple, lf_pure, v_pure, hT, hLf, hP => by
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      have hJeq : f l = J_sub := hi ⟨0, r.hn⟩
      let m := Pool.Kit.extent l T n d_kit a₀ b₀ i
      have hm_pos : 0 < m := by
        have hbin : 2 ^ d * m = poolKit_fullExtent r a₀ b₀ i := Pool.Kit.binary_length l hw i
        have hpos := poolKit_fullExtent_pos r ha₀ hb₀ i
        rw [← hbin] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      have hd_le : d ≤ g_use.depth := (leaf_le_circuitMaxDepth _).trans hd_sub
      have hhs : g_use.step * 2 ^ d * (m : ℝ) = g_use.span :=
        Pool.Kit.unit_length l hw i hg_span
      let g_leaf : Pool.Places T → Gradient := fun i' =>
        { base := g_use.base
          depth := g_use.depth
          step := g_use.span / (poolKit_fullExtent r a₀ b₀ i' : ℝ)
          bonus := g_use.bonus
          slack := g_use.slack
          span := g_use.span
          pos := g_use.pos
          pos' := hg_bonus i'
          slack_pos := g_use.slack_pos }
      have hraw_sym :
          W.At (Cone.up (g_use.base - g_use.span + g_use.bonus * 2 ^ d))
            (fun j u => sym j u l) :=
        Uniform.leaf_recovery (W := W) d g_leaf
          (fun i' y => r.digits l a₀ b₀ y i')
          (fun _ _ _ h => (r.digits l a₀ b₀).injective (funext h))
          (fun i' => Pool.Kit.unit_length l hw i' (by
            have hp : (poolKit_fullExtent r a₀ b₀ i' : ℝ) ≠ 0 := by
              exact_mod_cast (poolKit_fullExtent_pos r ha₀ hb₀ i').ne'
            dsimp [g_leaf]
            exact div_mul_cancel₀ _ hp))
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun _ j' => hg_bonus j')
          (fun i' k => h_at l d hw i' k) i
      have hi'_eval : ∀ k : Fin m,
          W.At (Cone.up (g_use.base - g_use.step * 2 ^ d * k.val))
            (fun j u => (r.site i).s.parse
              (Polynomial.evaluate (r.site i).r (r.site i).s.T n
                (r.matrix l (r.signal l a₀ b₀ (sym j u l)))) m k) := by
        intro k
        have hstep_eq : g_use.span / (poolKit_fullExtent r a₀ b₀ i : ℝ) = g_use.step := by
          have hp : (poolKit_fullExtent r a₀ b₀ i : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
          exact (div_eq_iff hp).mpr hg_span.symm
        have hk := h_at l d hw i k
        rw [hstep_eq] at hk
        have hdig : (fun j u => (r.site i).s.parse
            (Polynomial.evaluate (r.site i).r (r.site i).s.T n
              (r.matrix l (r.signal l a₀ b₀ (sym j u l)))) m k) =
            (fun j u => r.digits l a₀ b₀ (sym j u l) i k) := by
          funext j u
          exact congrFun (r.digits_eval l a₀ b₀ (sym j u l) i).symm k
        rw [hdig]
        exact hk
      let ch0 := Model.Chart.start (e := e) (I := fun l' _ => f l') (M := r.matrix) (A := r.site i)
        (x := fun l' j u => r.signal l' a₀ b₀ (sym j u l'))
        (h := H_f) (g := g_use) (N := poolKit_fullExtent r a₀ b₀ i) (hN := hN)
        l hw hi m M_leaf hm_pos
        ((hJeq ▸ ht_sym l).map (fun _ => r.signal l a₀ b₀))
        ((h0_sym l).map (fun _ => r.signal l a₀ b₀))
        hd_le hhs (hraw_sym.map (fun _ => r.signal l a₀ b₀)) hi'_eval
      have hT_eq : v_tuple = fun j u => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i) m
          (r.value l a₀ b₀ i (sym j u l)) := by
        rw [TupleNode.eq_def] at hT
        exact hT
      have hP_eq : v_pure = fun j u => lf_pure j u ⟨l, Finset.mem_singleton_self l⟩ := by
        rw [PureNode.eq_def] at hP
        exact hP
      have hv_fn : v_pure = fun j u => r.digits l a₀ b₀ (sym j u l) i := by
        rw [hP_eq]
        funext j u
        exact hLf j u ⟨l, Finset.mem_singleton_self l⟩
      let ch : Model.Chart r.matrix (r.site i) (fun l' j u => r.signal l' a₀ b₀ (sym j u l'))
          H_f g_use (poolKit_fullExtent r a₀ b₀ i) hN
          (.leaf (e := e) (I := fun l' _ => f l') l hw hi M_leaf)
          (cirArity r a₀ b₀ i (e := e) (I := fun l' _ => f l') (.leaf l hw hi M_leaf)) := ch0
      have ht_leaf : ∀ j u (d' : ch.D), ch.tuple j u d' = v_tuple j u ((Equiv.refl _).symm d') := by
        intro j u d'
        rw [hT_eq]
        rfl
      have hp_leaf : ch.pure = v_pure := by
        rw [hv_fn]
        funext j u k
        change (r.site i).s.parse
          (Polynomial.evaluate (r.site i).r (r.site i).s.T n
            (r.matrix l (r.signal l a₀ b₀ (sym j u l)))) m k =
          r.digits l a₀ b₀ (sym j u l) i k
        exact congrFun (r.digits_eval l a₀ b₀ (sym j u l) i).symm k
      exact cirBuildChart_pack ch (Equiv.refl _) ht_leaf hp_leaf
  | d, _, _, .gate (T := T_L) (U := T_R) a he hd left right B_gate, hd_sub,
      v_tuple, lf_pure, v_pure, hT, hLf, hP => by
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      have _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      obtain ⟨vTL, vTR, hTL, hTR, hSampT, hGateT⟩ := tupleNode_gate_elim hT
      obtain ⟨vPL, vPR, hPL, hPR, hSampP, hHasP⟩ := pureNode_gate_elim hP
      obtain ⟨chL, eDL, htL, hpL⟩ := cirBuildChart r f a₀ b₀ ha₀ hb₀ i H_f hHf g_use hN sym
        ht_sym h0_sym hg_base hg_span hg_bonus hθ h_at left
        ((circuitMaxDepth_left_le left right B_gate).trans hd_sub)
        vTL (fun j u l => lf_pure j u ⟨l.1, mem_unionCls_left l.2⟩) vPL hTL
        (fun j u l => hLf j u ⟨l.1, mem_unionCls_left l.2⟩) hPL
      obtain ⟨chR_raw, eDR_raw, htR_raw, hpR_raw⟩ := cirBuildChart r f a₀ b₀ ha₀ hb₀ i H_f hHf g_use
        hN sym ht_sym h0_sym hg_base hg_span hg_bonus hθ h_at right
        ((circuitMaxDepth_right_le left right B_gate).trans hd_sub)
        vTR (fun j u l => lf_pure j u ⟨l.1, mem_unionCls_right T_L l.2⟩) vPR hTR
        (fun j u l => hLf j u ⟨l.1, mem_unionCls_right T_L l.2⟩) hPR
      let mL := cirArity r a₀ b₀ i left
      have hm_lr : cirArity r a₀ b₀ i right = mL := cirArity_left_eq_right r a₀ b₀ i left right
      let chR := chartCast hm_lr chR_raw
      let eDR : cirTupleD r a₀ b₀ i right ≃ chR.D :=
        eDR_raw.trans (Equiv.cast (chartCast_D hm_lr chR_raw).symm)
      have htR : ∀ j u (d' : chR.D), chR.tuple j u d' = vTR j u (eDR.symm d') := by
        intro j u d'
        rw [chartCast_tuple, htR_raw]
        rfl
      have hpR : ∀ j u k, chR.pure j u k = vPR j u (k.cast hm_lr.symm) := by
        intro j u k
        rw [chartCast_pure, hpR_raw]
      have hGateArity : 2 * mL = cirArity r a₀ b₀ i (.gate a he hd left right B_gate) := by
        simp [cirArity, mL]
      let fT : (cirTupleD r a₀ b₀ i (.gate (T := T_L) (U := T_R) a he hd left right B_gate) →
            (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)) →
          (chL.D × chR.D → (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)) :=
        fun g p => g (eDL.symm p.1, eDR.symm p.2)
      let tupleJoin : W.Val (fun _ => chL.D × chR.D →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)) :=
        fun j u => fT (v_tuple j u)
      let fP : (Fin (cirArity r a₀ b₀ i (.gate (T := T_L) (U := T_R) a he hd left right B_gate)) →
            Local.FieldAt (r.ctx.v i)) →
          (Fin (2 * mL) → Local.FieldAt (r.ctx.v i)) :=
        fun g k => g (k.cast hGateArity)
      let pureJoin : W.Val (fun _ => Fin (2 * mL) → Local.FieldAt (r.ctx.v i)) :=
        fun j u => fP (v_pure j u)
      have hb_d : g_use.base ≤ levelTop H_f d := by
        dsimp [levelTop]
        calc g_use.base ≤ H_f := hg_base
          _ = 1 * H_f := (one_mul _).symm
          _ ≤ 3 ^ d * H_f := mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hHf
      have haux_join : Sample W a.mid tupleJoin :=
        ⟨hSampT.typed.map (fun _ => fT), hSampT.floor.map (fun _ => fT)⟩
      have hfield_join : Sample W a.mid pureJoin :=
        ⟨hSampP.typed.map (fun _ => fP), hSampP.floor.map (fun _ => fP)⟩
      have hg_join : Terms.Gate W a chL.tuple chR.tuple tupleJoin (levelTop H_f d) := by
        intro p₁ p₂
        have hG := hGateT (eDL.symm p₁) (eDR.symm p₂)
        have heq1 : (fun j u => chL.tuple j u p₁ * chR.tuple j u p₂ - tupleJoin j u (p₁, p₂)) =
            (fun j u => vTL j u (eDL.symm p₁) * vTR j u (eDR.symm p₂) -
              v_tuple j u (eDL.symm p₁, eDR.symm p₂)) := by
          funext j u
          rw [htL, htR]
        rw [heq1]
        exact hG
      have hp_join : W.Has (mask a.all a.mid (levelTop H_f d)
            (Fin (2 * mL) → Local.FieldAt (r.ctx.v i)))
          (fun j u => convolve (chL.pure j u) (chR.pure j u) - pureJoin j u) := by
        have heq2 : (fun j u => convolve (chL.pure j u) (chR.pure j u) - pureJoin j u) =
            (fun j u => convolve (vPL j u) (fun k => vPR j u (k.cast hm_lr.symm)) -
              fun k => v_pure j u (k.cast hGateArity)) := by
          funext j u
          rw [hpL]
          congr 1
          congr 1
          funext k
          exact hpR j u k
        rw [heq2]
        exact hHasP
      let ch0 := chL.join chR he hd B_gate tupleJoin pureJoin hHf hb_d (hθ he)
        haux_join hfield_join hg_join hp_join
      let ch := chartCast hGateArity ch0
      let eD : cirTupleD r a₀ b₀ i (.gate (T := T_L) (U := T_R) a he hd left right B_gate) ≃ ch.D :=
        (eDL.prodCongr eDR).trans (Equiv.cast (chartCast_D hGateArity ch0).symm)
      have ht_gate : ∀ j u (d' : ch.D), ch.tuple j u d' = v_tuple j u (eD.symm d') := by
        intro j u d'
        rw [chartCast_tuple]
        rfl
      have hp_gate : ch.pure = v_pure := by
        funext j u k
        rw [chartCast_pure]
        exact congrArg (v_pure j u) (Fin.ext rfl)
      exact cirBuildChart_pack ch eD ht_gate hp_gate

private theorem rising_cast {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {L : ScaledModel v κ} {W : World L.series} {R_s : Type} [CommRing R_s] {g : Gradient}
    {d m₁ m₂ : ℕ} (hm : m₁ = m₂) {I_t : Type} [Fintype I_t] {p : Terms I_t} {B : Sector}
    {x : W.Val (fun _ => I_t → R_s)} (h : Terms.Rising W g d m₁ p B x) :
    Terms.Rising W g d m₂ p B x := by
  subst hm
  exact h

private theorem linked_fieldEval_cast {K : Type} [Field K] [NumberField K] {v : FinPlace K}
    {κ : ℝ} {L : ScaledModel v κ} {W : World L.series} {R_s F_s : Type} [CommRing R_s]
    [Field F_s] [Finite F_s] {S : Sector} {t : ℝ} {I_t : Type} [Fintype I_t]
    {p : Terms I_t} (b_hom : R_s →+* F_s) {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {x : W.Val (fun _ => I_t → R_s)} {y : W.Val (fun _ => Fin m₁ → F_s)}
    (h : Linked W S t (fun j u => p.fieldEval b_hom m₁ (x j u)) y) :
    Linked W S t (fun j u => p.fieldEval b_hom m₂ (x j u))
      (fun j u k => y j u (k.cast hm.symm)) := by
  subst hm
  exact h

private theorem cirBuildRising {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) (a₀ b₀ : ℕ)
    (i : Pool.Places T)
    {w : FinPlace K} {κ : ℝ} {L : ScaledModel w κ} {W : World L.series}
    (H_f : ℝ) (hHf : 0 ≤ H_f) (g_back : Gradient)
    (hN : 0 < poolKit_fullExtent r a₀ b₀ i)
    (sym : W.Val (fun _ => MultiLeafInput r a₀ b₀))
    (ht_sym : ∀ l, W.Typed (f l) (fun j u => sym j u l))
    (h0_sym : ∀ l, W.At 0 (fun j u => sym j u l))
    (hg_base : g_back.base ≤ H_f)
    (hg_span : g_back.step * (poolKit_fullExtent r a₀ b₀ i : ℝ) = g_back.span)
    {e : ℝ}
    (hθ : ∀ {a : OAI.NumberTheory.Beal.Angle}, a.η ≤ e → a.η / 2 * g_back.span ≤ g_back.slack)
    (h_at : ∀ (l : Leaves J₀ Z) (d' : ℕ), portion l = 1 / (2 : ℝ) ^ d' →
      ∀ j : Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i),
        W.At (Cone.up (g_back.base - g_back.span + g_back.step * 2 ^ d' * j.val))
          (fun z w' => r.digits l a₀ b₀ (sym z w' l) i j)) :
    ∀ {d : ℕ} {T_s : Finset (Leaves J₀ Z)} {J_sub : Sector}
      (C_sub : Circuit K (Leaves J₀ Z) n e portion (fun l _ => f l) d T_s J_sub),
      circuitMaxDepth C_sub ≤ g_back.depth →
      ∀ (v_tuple : W.Val (fun _ => cirTupleD r a₀ b₀ i C_sub →
          (r.site i).s.Trunc (poolKit_fullExtent r a₀ b₀ i)))
        (lf_pure : W.Val (fun _ => LeafSlice r a₀ b₀ i T_s))
        (v_pure : W.Val (fun _ => Fin (cirArity r a₀ b₀ i C_sub) → Local.FieldAt (r.ctx.v i))),
      TupleNode r a₀ b₀ i H_f C_sub sym v_tuple →
      (∀ j u (l' : ↥T_s), lf_pure j u l' = r.digits l'.1 a₀ b₀ (sym j u l'.1) i) →
      PureNode r f a₀ b₀ i H_f C_sub lf_pure v_pure →
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      ∃ (p_t : Terms (cirTupleD r a₀ b₀ i C_sub)),
        Terms.Rising W g_back d (cirArity r a₀ b₀ i C_sub) p_t J_sub v_tuple ∧
        Linked W J_sub (levelTop H_f d)
          (fun j u => p_t.fieldEval ((r.site i).s.base hN) (cirArity r a₀ b₀ i C_sub) (v_tuple j u))
          v_pure
  | d, _, J_sub, .leaf l hw hi M_leaf, hd_sub, v_tuple, lf_pure, v_pure, hT, hLf, hP => by
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      have hJeq : f l = J_sub := hi ⟨0, r.hn⟩
      have _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      let m := Pool.Kit.extent l T n d_kit a₀ b₀ i
      have hd_le : d ≤ g_back.depth := (leaf_le_circuitMaxDepth _).trans hd_sub
      have hhs : g_back.step * 2 ^ d * (m : ℝ) = g_back.span :=
        Pool.Kit.unit_length l hw i hg_span
      have hrising := r.upward_actual l (W := W) (a := a₀) (b := b₀) (k := d)
        (N := poolKit_fullExtent r a₀ b₀ i) g_back i (fun j u => sym j u l)
        (hJeq ▸ ht_sym l) (h0_sym l) hd_le hhs (h_at l d hw)
      have hT_eq : v_tuple = fun j u => (r.site i).s.series (poolKit_fullExtent r a₀ b₀ i) m
          (r.value l a₀ b₀ i (sym j u l)) := by
        rw [TupleNode.eq_def] at hT
        exact hT
      have hP_eq : v_pure = fun j u => lf_pure j u ⟨l, Finset.mem_singleton_self l⟩ := by
        rw [PureNode.eq_def] at hP
        exact hP
      have hv_fn : v_pure = fun j u => r.digits l a₀ b₀ (sym j u l) i := by
        rw [hP_eq]
        funext j u
        exact hLf j u ⟨l, Finset.mem_singleton_self l⟩
      have heval_eq :
          (fun j u => (leaf m).fieldEval ((r.site i).s.base hN) m
            ((r.site i).s.series (poolKit_fullExtent r a₀ b₀ i) m
              (r.value l a₀ b₀ i (sym j u l)))) =
          (fun j u => r.digits l a₀ b₀ (sym j u l) i) := by
        funext j u
        rw [Uniform.series_field]
        exact (r.digits_eval l a₀ b₀ (sym j u l) i).symm
      have hlinked0 :
          Linked W J_sub (levelTop H_f d)
            (fun j u => (leaf m).fieldEval ((r.site i).s.base hN) m
              ((r.site i).s.series (poolKit_fullExtent r a₀ b₀ i) m
                (r.value l a₀ b₀ i (sym j u l))))
            (fun j u => r.digits l a₀ b₀ (sym j u l) i) := by
        rw [heval_eq]
        exact Linked.refl
          ((hJeq ▸ ht_sym l).map (fun _ y => r.digits l a₀ b₀ y i))
          ((h0_sym l).of_factors (.of_forall fun _ _ _ h => congrArg (fun y => r.digits l a₀ b₀ y i) h))
      rw [← hv_fn] at hlinked0
      let p_leaf : Terms (cirTupleD r a₀ b₀ i (.leaf (e := e) (I := fun l' _ => f l') l hw hi M_leaf)) := leaf m
      have hrising' : Terms.Rising W g_back d
          (cirArity r a₀ b₀ i (e := e) (I := fun l' _ => f l') (.leaf l hw hi M_leaf))
          p_leaf J_sub v_tuple := by
        rw [hT_eq]
        exact hrising
      have hlinked' : Linked W J_sub (levelTop H_f d)
          (fun j u => p_leaf.fieldEval ((r.site i).s.base hN)
            (cirArity r a₀ b₀ i (e := e) (I := fun l' _ => f l') (.leaf l hw hi M_leaf)) (v_tuple j u))
          v_pure := by
        rw [hT_eq]
        exact hlinked0
      exact ⟨p_leaf, hrising', hlinked'⟩
  | d, _, _, .gate (T := T_L) (U := T_R) a he hd left right B_gate, hd_sub,
      v_tuple, lf_pure, v_pure, hT, hLf, hP => by
      let _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      let _ := Local.finite (r.ctx.v i)
      have _ := (r.site i).s.finite_trunc (poolKit_fullExtent r a₀ b₀ i)
      obtain ⟨vTL, vTR, hTL, hTR, hSampT, hGateT⟩ := tupleNode_gate_elim hT
      obtain ⟨vPL, vPR, hPL, hPR, hSampP, hHasP⟩ := pureNode_gate_elim hP
      obtain ⟨pL, hRisL, hLnkL⟩ :=
        cirBuildRising r f a₀ b₀ i H_f hHf g_back hN sym ht_sym h0_sym
          hg_base hg_span hθ h_at left
          ((circuitMaxDepth_left_le left right B_gate).trans hd_sub)
          vTL (fun j u l => lf_pure j u ⟨l.1, mem_unionCls_left l.2⟩) vPL hTL
          (fun j u l => hLf j u ⟨l.1, mem_unionCls_left l.2⟩) hPL
      obtain ⟨pR, hRisR_raw, hLnkR_raw⟩ :=
        cirBuildRising r f a₀ b₀ i H_f hHf g_back hN sym ht_sym h0_sym
          hg_base hg_span hθ h_at right
          ((circuitMaxDepth_right_le left right B_gate).trans hd_sub)
          vTR (fun j u l => lf_pure j u ⟨l.1, mem_unionCls_right T_L l.2⟩) vPR hTR
          (fun j u l => hLf j u ⟨l.1, mem_unionCls_right T_L l.2⟩) hPR
      let mL := cirArity r a₀ b₀ i left
      have hm_lr : cirArity r a₀ b₀ i right = mL := cirArity_left_eq_right r a₀ b₀ i left right
      have hRisR := rising_cast hm_lr hRisR_raw
      have hLnkR := linked_fieldEval_cast ((r.site i).s.base hN) hm_lr hLnkR_raw
      have hGateArity : 2 * mL = cirArity r a₀ b₀ i (.gate a he hd left right B_gate) := by
        simp [cirArity, mL]
      have hb_d : g_back.base ≤ levelTop H_f d := by
        dsimp [levelTop]
        calc g_back.base ≤ H_f := hg_base
          _ = 1 * H_f := (one_mul _).symm
          _ ≤ 3 ^ d * H_f := mul_le_mul_of_nonneg_right
              (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hHf
      have hRis_gate := Terms.Rising.gate hRisL hRisR hSampT hb_d (hθ he) hGateT
      have hlev : levelTop H_f (d + 1) = 3 * levelTop H_f d := by
        dsimp [levelTop]
        rw [pow_succ']
        ring
      rw [hlev] at hLnkL hLnkR
      have hmask := Terms.Gate.field_mask pL pR hGateT le_rfl ((r.site i).s.base hN)
        hRisL.short hRisR.short
      have hLnk_gate := Linked.gate a (Shadow.Runtime.level_nonneg hHf d) hLnkL hLnkR
        (hSampT.typed.map (fun _ => (pL.join pR).fieldEval ((r.site i).s.base hN) (2 * mL)))
        hSampP.typed
        (hSampT.floor.map (fun _ => (pL.join pR).fieldEval ((r.site i).s.base hN) (2 * mL)))
        hSampP.floor
        convolve convolve_left convolve_right hmask hHasP
      have hLnk_cast := linked_fieldEval_cast ((r.site i).s.base hN) hGateArity hLnk_gate
      have hv_eq : (fun j u k => v_pure j u ((k.cast hGateArity.symm).cast hGateArity)) = v_pure := by
        funext j u k
        exact congrArg (v_pure j u) (Fin.ext rfl)
      rw [hv_eq] at hLnk_cast
      exact ⟨pL.join pR, rising_cast hGateArity hRis_gate, hLnk_cast⟩

theorem multiLeaf_charge_eq_logSize {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (f : Leaves J₀ Z → Sector) {J : Sector} (hf_mass : ∀ l, (f l).mass = J.mass)
    (a₀ b₀ : ℕ) (H : ℝ) :
    let _ := multiLeafInput_finite r a₀ b₀
    let _ := multiLeafInput_nonempty r a₀ b₀
    Carry.charge (Cone.Rows.pi fun l => r.letters l a₀ b₀ (f l)) (fun _ => H) =
      J.mass * H * r.ctx.logSize (poolKit_fullExtent r a₀ b₀) := by
  let _ := multiLeafInput_finite r a₀ b₀
  let _ := multiLeafInput_nonempty r a₀ b₀
  have hlog : r.ctx.logSize (poolKit_fullExtent r a₀ b₀) =
      (Module.finrank ℚ K : ℝ) * ((n : ℝ) * Pool.amount v T n
        (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)) := by
    have hsum_l : ∑ l : Leaves J₀ Z, r.ctx.logSize (Pool.Kit.extent l T n d_kit a₀ b₀) =
        ∑ l : Leaves J₀ Z,
          (Module.finrank ℚ K : ℝ) * ((n : ℝ) * (portion l * Pool.amount v T n
            (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀))) := by
      refine Finset.sum_congr rfl fun l _ => (r.valid_signal l a₀ b₀).2
    have hlhs : ∑ l : Leaves J₀ Z, r.ctx.logSize (Pool.Kit.extent l T n d_kit a₀ b₀) =
        r.ctx.logSize (poolKit_fullExtent r a₀ b₀) := by
      simp only [Context.logSize]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hds := Pool.depth_sum (n := n) (T := T) (d := d_kit) (a := a₀) (b := b₀)
        Pool.count (Pool.sum_count J₀ Z) i
      exact_mod_cast hds
    rw [← hlhs, hsum_l]
    have hfac : (∑ l : Leaves J₀ Z,
        (Module.finrank ℚ K : ℝ) * ((n : ℝ) * (portion l * Pool.amount v T n
          (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)))) =
        (Module.finrank ℚ K : ℝ) * ((n : ℝ) * Pool.amount v T n
          (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀)) *
        ∑ l : Leaves J₀ Z, portion l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hfac, Erdos137.Up.portions J₀ Z, mul_one]
  rw [Carry.charge_pi]
  simp_rw [r.letters_charge _ a₀ b₀, hf_mass]
  have hrhs : (∑ l : Leaves J₀ Z,
      J.mass * H * ((Module.finrank ℚ K : ℝ) * ((n : ℝ) * (portion l * Pool.amount v T n
        (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀))))) =
      J.mass * H * ((Module.finrank ℚ K : ℝ) * ((n : ℝ) * Pool.amount v T n
        (Pool.denom J₀ Z * d_kit) (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀))) *
      ∑ l : Leaves J₀ Z, portion l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hrhs, Erdos137.Up.portions J₀ Z, mul_one, hlog]

private theorem sum_mass_eq_logSize {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    (a₀ b₀ : ℕ) (J : Sector) (H : ℝ) :
    (∑ i : Pool.Places T,
      Erdos137.Scalar.Frame.Cold.Prior.mass J (poolKit_fullExtent r a₀ b₀ i)
        (Local.FieldAt (r.ctx.v i)) H) =
      J.mass * H * r.ctx.logSize (poolKit_fullExtent r a₀ b₀) := by
  have hterm : ∀ i : Pool.Places T,
      Erdos137.Scalar.Frame.Cold.Prior.mass J (poolKit_fullExtent r a₀ b₀ i)
        (Local.FieldAt (r.ctx.v i)) H =
      J.mass * H * ((poolKit_fullExtent r a₀ b₀ i : ℝ) *
        ((r.ctx.v i).f * Real.log (r.ctx.v i).resPrime.val)) := by
    intro i
    have _ := Local.finite (r.ctx.v i)
    rw [Erdos137.Scalar.Frame.Cold.Prior.mass_def, Local.card (r.ctx.v i),
      Nat.cast_pow, Real.log_pow]
  simp_rw [hterm, ← Finset.mul_sum, Context.logSize]

private theorem goodOpening_pack {K X : Type} [Field K] [NumberField K]
    [Finite X] [Nonempty X] {A : Env X} {P : Shadow.Stage K A}
    {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {s M ε : ℝ}
    {V : Read L.series (fun _ => P.env)}
    (R : Shadow.Stage K P.env) (Z : Type) [Finite Z] [Nonempty Z]
    (B : Env Z) (Q : Shadow.Stage K B) (e : X ≃ Z)
    (t : Twin (P.join R) Q L e) (m : Twin.Mounted t s)
    (I : Type) [Fintype I] (c : I → Column t.q.work.Y)
    (a : Cone.Rows X) (ha : a.env = A) (D : Carry.Tilt a)
    (F : Forest L Q.env) (u H x y : ℝ)
    (p : m.Plan ha D c (extendRead R V) F u H)
    (h1 : M - x ≤ F.low - Q.base) (h2 : Carry.charge a (fun _ => H) ≤ M + y)
    (h3 : 4 * x + 3 * y + 6 * P.err + 7 * R.err + 7 * Q.err ≤ ε) :
    ∃ (R' : Shadow.Stage K P.env) (Z' : Type) (_ : Finite Z') (_ : Nonempty Z')
      (B' : Env Z') (Q' : Shadow.Stage K B') (e' : X ≃ Z')
      (t' : Twin (P.join R') Q' L e') (m' : Twin.Mounted t' s)
      (I' : Type) (_ : Fintype I') (c' : I' → Column t'.q.work.Y)
      (a' : Cone.Rows X) (ha' : a'.env = A) (D' : Carry.Tilt a') (F' : Forest L Q'.env)
      (u' H' x' y' : ℝ),
      Nonempty (m'.Plan ha' D' c' (extendRead R' V) F' u' H') ∧
      M - x' ≤ F'.low - Q'.base ∧ Carry.charge a' (fun _ => H') ≤ M + y' ∧
      4 * x' + 3 * y' + 6 * P.err + 7 * R'.err + 7 * Q'.err ≤ ε :=
  ⟨R, Z, inferInstance, inferInstance, B, Q, e, t, m, I, inferInstance, c,
   a, ha, D, F, u, H, x, y, ⟨p⟩, h1, h2, h3⟩

/-- Multi-leaf `GoodOpening` certificate for the deterministic `multiLeafFleet` (`Q = PUnit`)
built via `cirCompileTuple`, `cirCompilePure`, `cirBuildChart`, `cirBuildRising`,
`Presentation.install`, `Twin.literal_extended`, `Model.live_paired`, and `via_plans`. -/
theorem multiLeaf_goodOpening {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (hf_mass : ∀ l : Leaves J₀ Z, (f l).mass = J.mass)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {s H ε_aux : ℝ} (hs_nn : 0 ≤ s) (hH : 0 ≤ H) (he0 : 0 ≤ e) (hε_aux : 0 < ε_aux)
    (hs : ∀ i : Pool.Places T,
      2 * (H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ s)
    (hHf : s + H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2) + s / 2 ≤ H_f) :
    let _ := multiLeafInput_finite r a₀ b₀
    let _ := multiLeafInput_nonempty r a₀ b₀
    let fleet := multiLeafFleet r F₀ a₀ b₀
    let uQ := Context.ask K PUnit.{1} n J (multiLeaf_uMod r a₀ b₀) H
    let M := J.mass * H * r.ctx.logSize (poolKit_fullExtent r a₀ b₀)
    let δ :=
      4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
      6 * fleet.work.err + ε_aux
    GoodOpening B₀ fleet.work (fleet.work.aux + Prior.outputs uQ (Prior.vector_typed fleet)) s M δ := by
  have _ : Finite (MultiLeafInput r a₀ b₀) := multiLeafInput_finite r a₀ b₀
  have _ : Nonempty (MultiLeafInput r a₀ b₀) := multiLeafInput_nonempty r a₀ b₀
  have _ : NeZero n := ⟨r.hn.ne'⟩
  let fleet := multiLeafFleet r F₀ a₀ b₀
  let C := F₀.D PUnit.unit
  let u := s / 2
  have hu_pos : 0 ≤ u := by dsimp [u]; positivity
  have hshift : 2 * u ≤ s := by dsimp [u]; linarith
  let D_max := circuitMaxDepth C
  have hD_eq : D_max = circuitMaxDepth (F₀.D PUnit.unit) := rfl
  let H_plan := H + (D_max : ℝ) * e * u
  have h1_nn : 0 ≤ (D_max : ℝ) * e * u := by positivity
  have hsH_Hf : s + H_plan + u ≤ H_f := by
    dsimp [H_plan, u]
    rw [hD_eq]
    linarith [hHf]
  have hs_le_Hf : s ≤ H_f := by linarith [hHf, hH, hs_nn, hu_pos, h1_nn, hsH_Hf]
  have hHf_nn : 0 ≤ H_f := le_trans hs_nn hs_le_Hf
  have hsH_ring : s ≤ H_f := hs_le_Hf
  have hH_le_Hf : H ≤ H_f := by linarith [hHf, hH, hs_nn, hu_pos, h1_nn, hsH_Hf]
  let N_all := poolKit_fullExtent r a₀ b₀
  have hN_pos : ∀ i : Pool.Places T, 0 < N_all i := poolKit_fullExtent_pos r ha₀ hb₀
  have hm_mod : r.ctx.Moduli N_all (multiLeaf_uMod r a₀ b₀) :=
    Pool.valid r.closed r.he r.hf r.label_eq
      (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀) r.hd
  have hu_ne : ∀ j, multiLeaf_uMod r a₀ b₀ j ≠ 0 :=
    fun j => (Pool.width_pos (K := K) (T := T) (v := v) (n := n)
      (d := Pool.denom J₀ Z * d_kit) (a := Pool.denom J₀ Z * a₀) (b := Pool.denom J₀ Z * b₀) j).ne'
  let uQ := Context.ask K PUnit.{1} n J (multiLeaf_uMod r a₀ b₀) H
  let a_rows : Cone.Rows (MultiLeafInput r a₀ b₀) :=
    Cone.Rows.pi fun l : Leaves J₀ Z => r.letters l a₀ b₀ (f l)
  have ha_rows : a_rows.env = multiLeafEnv r f a₀ b₀ := by
    rw [Cone.Rows.env_pi]
    refine Env.ext fun J' u₁ u₂ => ?_
    exact forall_congr' fun l => by
      dsimp only
      rw [r.letters_env l a₀ b₀ (f l)]
  let D_tilt : Carry.Tilt a_rows :=
    { slope := fun idx => (r.tilt idx.1 a₀ b₀ (f idx.1)).slope idx.2
      bounded := fun idx => (r.tilt idx.1 a₀ b₀ (f idx.1)).bounded idx.2 }
  let g₀ : Pool.Places T → Gradient := fun i =>
    { base := s
      depth := D_max
      step := u / (N_all i : ℝ)
      bonus := H_plan
      slack := e / 2 * u
      span := u
      pos := by positivity
      pos' := by
        have hp : (0 : ℝ) < N_all i := by exact_mod_cast hN_pos i
        rw [le_div_iff₀ hp]
        have hsi := hs i
        rw [← hD_eq] at hsi
        dsimp [H_plan, u] at hsi ⊢
        linarith
      slack_pos := by positivity }
  let ringCoeffSum := ∑ i : Pool.Places T, cirTupleErrCoeff r a₀ b₀ i H_f C
  let pureCoeffSum := ∑ i : Pool.Places T, cirPureErrCoeff r a₀ b₀ i H_f C
  obtain ⟨ℓ_ring, hℓ_ring, hℓ_ring_bound⟩ :=
    exists_exp_neg_div_four_le ringCoeffSum (ε_aux / 14) (by positivity)
  obtain ⟨ℓ_pg, hℓ_pg, hℓ_pg_bound⟩ :=
    exists_exp_neg_div_four_le pureCoeffSum (ε_aux / 14) (by positivity)
  have hl_fleet : ∀ l : Leaves J₀ Z, fleet.work.env.Typed (f l) (fun y => fleet.work.proj y l) :=
    fun l _ _ h => (fleet.work.loc h l) le_rfl
  let foldRes := cirTupleFold r f a₀ b₀ fleet.work.env fleet.work.proj hl_fleet
    s H_f ℓ_ring hs_nn hsH_ring hℓ_ring C Finset.univ
  have hPortable_fleet : Carry.Portable fleet.work s :=
    multiLeafFleet_portable r F₀ a₀ b₀ hs_nn hs_le_Hf
  have hPortable_all : Carry.Portable (fleet.work.join foldRes.R) s :=
    hPortable_fleet.join foldRes.portable
  apply Carry.via_plans
  intro L
  let pureRes := fun i : Pool.Places T =>
    cirCompilePure r f a₀ b₀ i L s H H_f ℓ_pg hs_nn hH hs_le_Hf hH_le_Hf hℓ_pg C
  let e_total : MultiLeafInput r a₀ b₀ ≃ ∀ i : Pool.Places T, (pureRes i).X₀ :=
    (leafSliceUnivEquiv r a₀ b₀).trans
      (Equiv.piCongrRight fun i => (pureRes i).leafIso.symm)
  have hiso_total : (multiLeafEnv r f a₀ b₀).IsIso (Env.pi fun i => (pureRes i).A₀) e_total := by
    have hstep1 := leafSliceUniv_isIso r f a₀ b₀
    have hstep2 : (Env.pi fun i : Pool.Places T => leafEnv r f a₀ b₀ i univ).IsIso
        (Env.pi fun i : Pool.Places T => (pureRes i).A₀)
        (Equiv.piCongrRight fun i => (pureRes i).leafIso.symm) := by
      intro J' u₁ u₂
      constructor
      · intro h i
        refine ((pureRes i).isIso J' _ _).mpr ?_
        change (leafEnv r f a₀ b₀ i univ).rel J'
          ((pureRes i).leafIso ((pureRes i).leafIso.symm (u₁ i)))
          ((pureRes i).leafIso ((pureRes i).leafIso.symm (u₂ i)))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h i
      · intro h i
        have hi := ((pureRes i).isIso J'
          ((Equiv.piCongrRight fun i => (pureRes i).leafIso.symm) u₁ i)
          ((Equiv.piCongrRight fun i => (pureRes i).leafIso.symm) u₂ i)).mp (h i)
        change (leafEnv r f a₀ b₀ i univ).rel J'
          ((pureRes i).leafIso ((pureRes i).leafIso.symm (u₁ i)))
          ((pureRes i).leafIso ((pureRes i).leafIso.symm (u₂ i))) at hi
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hi
        exact hi
    exact hstep1.trans hstep2
  have hlev0 : levelTop H 0 = H := by simp [levelTop]
  let x_inst : ∀ i : Pool.Places T, (pureRes i).X →
      Fin (N_all i) → Local.FieldAt (r.ctx.v i) :=
    fun i u_x k => (pureRes i).x u_x (k.cast (cirArity_root r a₀ b₀ i C).symm)
  have htree_inst : ∀ i : Pool.Places T,
      RingTree L (Local.FieldAt (r.ctx.v i)) (pureRes i).U (x_inst i) J H
        (pureRes i).stage.base (cirFallSum r a₀ b₀ i H C) := by
    intro i
    have htree0 : RingTree L (Local.FieldAt (r.ctx.v i)) (pureRes i).U (pureRes i).x J H
        (pureRes i).stage.base (cirFallSum r a₀ b₀ i H C) := by
      have ht := (pureRes i).tree
      rwa [hlev0] at ht
    exact ringTree_cast (cirArity_root r a₀ b₀ i C) htree0
  obtain ⟨Q, t, m_inst, G_forest, send, hQbase, hQerr, hGlow, hsend, hseen, hpure⟩ :=
    Presentation.install (p := fun i => (pureRes i).pres) (hp := fun i => (pureRes i).isOver)
      htree_inst hiso_total (hPortable_all.at_model L)
  have hsend_digits : ∀ (y : t.q.work.Y) (i : Pool.Places T) (l : ↥(Finset.univ : Finset (Leaves J₀ Z))),
      (pureRes i).leafIso ((pureRes i).π₀ (send y i)) l =
        r.digits l.1 a₀ b₀ (fleet.work.proj (foldRes.R.proj (t.q.work.proj y)) l.1) i := by
    intro y i l
    have hs1 : (pureRes i).leafIso ((pureRes i).π₀ (send y i)) =
        (pureRes i).leafIso (e_total ((fleet.work.join foldRes.R).proj (t.q.work.proj y)) i) :=
      congrArg (pureRes i).leafIso (hsend y i)
    have hs2 : e_total ((fleet.work.join foldRes.R).proj (t.q.work.proj y)) i =
        (pureRes i).leafIso.symm (leafSliceUnivEquiv r a₀ b₀
          (fleet.work.proj (foldRes.R.proj (t.q.work.proj y))) i) := rfl
    exact congrFun (hs1.trans (by rw [hs2, Equiv.apply_symm_apply])) l
  let c : Pool.Places T → Column t.q.work.Y := fun i =>
    { R := Local.Ext (r.ctx.divides i) (r.ctx.simple i) n
      F := Local.FieldAt (r.ctx.v i)
      comm := inferInstance
      domain := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
      field := inferInstance
      s := (r.site i).s
      g := g₀ i
      C := J
      n := N_all i
      pos := hN_pos i
      h := H
      t := H_f
      hot := by dsimp [g₀]; linarith
      spare := by
        dsimp [g₀, H_plan]
        linarith
      width := by
        have hp : (N_all i : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i).ne'
        dsimp [g₀]
        exact div_mul_cancel₀ u hp
      raw := fun y => (r.site i).extraction (N_all i)
        (fleet.out PUnit.unit (foldRes.R.proj (t.q.work.proj y)))
      clean := fun y => x_inst i (send y i) }
  have hClean : t.Pure c G_forest.observations :=
    hpure c (fun _ => rfl) fun i y y' hy => hy
  have hLiteral : t.Literal c
      (extendRead foldRes.R (Test.read L (fleet.work.aux + Prior.outputs uQ (Prior.vector_typed fleet)))) :=
    Twin.literal_extended (P := fleet.work) (R := foldRes.R) t r.ctx r.hn
      N_all (Prior.vector_typed fleet) c hm_mod hu_ne (fun _ => rfl) (fun _ => PUnit.unit)
      (fun i z z' hred => congrFun hred i)
  have hproj_tz : ∀ {W : World L.series} {z : W.Val (fun _ => t.q.work.Y)},
      W.Assigns (fun _ => ((fleet.work.join foldRes.R).join t.q.work).env) z →
      (∀ l : Leaves J₀ Z,
        W.Typed (f l) (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w'))) l)) ∧
      (∀ l : Leaves J₀ Z,
        W.At 0 (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w'))) l)) := by
    intro W z hz_a
    have hz1 : W.Assigns (fun _ => foldRes.R.env) (fun j w' => t.q.work.proj (z j w')) :=
      hz_a.map (.of_forall fun _ => t.q.work.loc)
    have hz2 : W.Assigns (fun _ => fleet.work.env) (fun j w' => foldRes.R.proj (t.q.work.proj (z j w'))) :=
      hz1.map (.of_forall fun _ => foldRes.R.loc)
    have hz3 : W.Assigns (fun _ => multiLeafEnv r f a₀ b₀)
        (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w')))) :=
      hz2.map (.of_forall fun _ => fleet.work.loc)
    have hpi := World.assigns_pi.mp hz3
    exact ⟨fun l => (World.assigns_atom.mp (hpi l)).1,
           fun l => (World.assigns_atom.mp (hpi l)).2⟩
  have hPaired : ∀ i : Pool.Places T,
      (c i).Paired (m_inst.solid.r.shared ha_rows D_tilt.slope) := by
    intro i W z hz
    have _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    have _ := Local.finite (r.ctx.v i)
    have hz' := (Raised.seen m_inst.solid.r ha_rows D_tilt.slope).mp hz
    have hassigns := @World.Sees.assigns _ _ _ W
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).Y)
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).env) z
      (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m_inst.solid.r.U hz'.1
    obtain ⟨ht_sym, h0_sym⟩ := hproj_tz hassigns
    obtain ⟨hPR_aux, hsend_seen⟩ := hseen W (fun j w' => z j w') hz'.1
    obtain ⟨hfleet_seen, hfold_seen⟩ := (sees_steps fleet.work foldRes.R).mp hPR_aux
    have hv_fleet := multiLeafFleet_verified r F₀ a₀ b₀ L W
      (fun j w' => foldRes.R.proj (t.q.work.proj (z j w')))
      (by rw [Test.scale_one]; exact hfleet_seen) PUnit.unit (Finset.mem_univ PUnit.unit)
    have hDesc := (r.site i).descends r.matrix (C := C) hv_fleet (N_all i)
    have hTup := foldRes.sees L W (fun j w' => t.q.work.proj (z j w')) hfold_seen i (Finset.mem_univ i)
    have hPure := (pureRes i).sees W (fun j w' => send (z j w') i) (hsend_seen i)
    have hLf_eq : ∀ j u' (l' : ↥(Finset.univ : Finset (Leaves J₀ Z))),
        (pureRes i).leafIso ((pureRes i).π₀ (send (z j u') i)) l' =
          r.digits l'.1 a₀ b₀ (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j u'))) l'.1) i :=
      fun j u' l' => hsend_digits (z j u') i l'
    have h_at : ∀ (l : Leaves J₀ Z) (d' : ℕ), portion l = 1 / (2 : ℝ) ^ d' →
        ∀ (i' : Pool.Places T) (j : Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i')),
          W.At (Cone.up ((g₀ i).base -
              ((g₀ i).span / (N_all i' : ℝ)) * 2 ^ d' * j.val))
            (fun t' w' => r.digits l a₀ b₀
              (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i' j) := by
      intro l d' hw' i' j
      have hsub := hz'.2 ⟨l, ⟨i', j⟩⟩
      let g_tmp : Gradient :=
        { g₀ i with
          step := u / (N_all i' : ℝ)
          pos' := by
            have hp : (0 : ℝ) < N_all i' := by exact_mod_cast hN_pos i'
            rw [le_div_iff₀ hp]
            have hsj := hs i'
            rw [← hD_eq] at hsj
            dsimp [g₀, H_plan, u] at hsj ⊢
            linarith }
      have hspan_tmp : g_tmp.step * (N_all i' : ℝ) = g_tmp.span := by
        have hp : (N_all i' : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i').ne'
        exact div_mul_cancel₀ u hp
      have htv := r.tilt_value l a₀ b₀ (f l) i' j g_tmp d' (Pool.Kit.unit_length l hw' i' hspan_tmp)
      have hsub' : W.At (Cone.up (s + u * (r.tilt l a₀ b₀ (f l)).slope ⟨i', j⟩))
          (fun t' w' => r.digits l a₀ b₀
            (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i' j) := by
        dsimp only [a_rows, D_tilt] at hsub
        exact hsub
      have hsp_eq : u = g_tmp.span := rfl
      have hup : (g₀ i).base - ((g₀ i).span / (N_all i' : ℝ)) * 2 ^ d' * j.val =
          s + u * (r.tilt l a₀ b₀ (f l)).slope ⟨i', j⟩ := by
        rw [hsp_eq, htv]
        dsimp [g₀, g_tmp]
        ring
      rw [hup]
      exact hsub'
    have hθ_i : ∀ {a : OAI.NumberTheory.Beal.Angle}, a.η ≤ e → a.η / 2 * (g₀ i).span ≤ (g₀ i).slack :=
      fun ha => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hu_pos
    obtain ⟨ch0, _, _, hp0⟩ := cirBuildChart r f a₀ b₀ ha₀ hb₀ i H_f hHf_nn (g₀ i) (hN_pos i)
      (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w'))))
      ht_sym h0_sym hs_le_Hf
      (by
        have hp : (N_all i : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i).ne'
        exact div_mul_cancel₀ u hp)
      (fun i' => by
        have hp : (0 : ℝ) < N_all i' := by exact_mod_cast hN_pos i'
        rw [le_div_iff₀ hp]
        have hsj := hs i'
        rw [← hD_eq] at hsj
        dsimp [g₀, H_plan, u] at hsj ⊢
        linarith)
      hθ_i h_at C le_rfl
      (fun j w' => foldRes.val i (Finset.mem_univ i) (t.q.work.proj (z j w')))
      (fun j w' => (pureRes i).leafIso ((pureRes i).π₀ (send (z j w') i)))
      (fun j w' => (pureRes i).x (send (z j w') i))
      hTup hLf_eq hPure
    let ch := chartCast (cirArity_root r a₀ b₀ i C) ch0
    have hTraces := ch.recover _ hDesc
    rw [show levelTop H_f 0 = H_f by simp [levelTop]] at hTraces
    have hpure_eq : ch.pure = fun j w' => (c i).clean (z j w') := by
      funext j w' k
      rw [chartCast_pure, hp0]
    rw [hpure_eq] at hTraces
    exact ⟨ch.D, ch.finite, ch.p, ch.tuple, hTraces⟩
  have hFar : ∀ (W : World L.series) (z : W.Val fun _ => t.q.work.Y),
      m_inst.solid.r.Pins (D_tilt.high s H_plan u) W z →
      ∀ i : Pool.Places T, (c i).Far H_plan z := by
    intro W z hz i
    have _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    have _ := Local.finite (r.ctx.v i)
    have hassigns := @World.Sees.assigns _ _ _ W
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).Y)
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).env) z
      (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m_inst.solid.r.U hz.1
    obtain ⟨ht_sym, h0_sym⟩ := hproj_tz hassigns
    obtain ⟨hPR_aux, hsend_seen⟩ := hseen W (fun j w' => z j w') hz.1
    obtain ⟨hfleet_seen, hfold_seen⟩ := (sees_steps fleet.work foldRes.R).mp hPR_aux
    have hv_fleet := multiLeafFleet_verified r F₀ a₀ b₀ L W
      (fun j w' => foldRes.R.proj (t.q.work.proj (z j w')))
      (by rw [Test.scale_one]; exact hfleet_seen) PUnit.unit (Finset.mem_univ PUnit.unit)
    have hDesc := (r.site i).descends r.matrix (C := C) hv_fleet (N_all i)
    have hTup := foldRes.sees L W (fun j w' => t.q.work.proj (z j w')) hfold_seen i (Finset.mem_univ i)
    have hPure := (pureRes i).sees W (fun j w' => send (z j w') i) (hsend_seen i)
    have hLf_eq : ∀ j u' (l' : ↥(Finset.univ : Finset (Leaves J₀ Z))),
        (pureRes i).leafIso ((pureRes i).π₀ (send (z j u') i)) l' =
          r.digits l'.1 a₀ b₀ (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j u'))) l'.1) i :=
      fun j u' l' => hsend_digits (z j u') i l'
    let g_far := (g₀ i).far H_plan
    have hg_far_base : g_far.base ≤ H_f := by
      dsimp [g_far, Gradient.far, g₀]
      linarith
    have h_at : ∀ (l : Leaves J₀ Z) (d' : ℕ), portion l = 1 / (2 : ℝ) ^ d' →
        ∀ (i' : Pool.Places T) (j : Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i')),
          W.At (Cone.up (g_far.base -
              (g_far.span / (N_all i' : ℝ)) * 2 ^ d' * j.val))
            (fun t' w' => r.digits l a₀ b₀
              (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i' j) := by
      intro l d' hw' i' j
      have hsub := hz.2 ⟨l, ⟨i', j⟩⟩
      let g_tmp : Gradient :=
        { g_far with
          step := 2 * u / (N_all i' : ℝ)
          pos' := by
            have hp : (0 : ℝ) < N_all i' := by exact_mod_cast hN_pos i'
            rw [le_div_iff₀ hp]
            have hsj := hs i'
            rw [← hD_eq] at hsj
            dsimp [g_far, Gradient.far, g₀, H_plan, u] at hsj ⊢
            linarith }
      have hspan_tmp : g_tmp.step * (N_all i' : ℝ) = g_tmp.span := by
        have hp : (N_all i' : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i').ne'
        exact div_mul_cancel₀ (2 * u) hp
      have htv := r.tilt_value l a₀ b₀ (f l) i' j g_tmp d' (Pool.Kit.unit_length l hw' i' hspan_tmp)
      have hsub' : W.At (Cone.up (s + H_plan + 2 * u * (r.tilt l a₀ b₀ (f l)).slope ⟨i', j⟩))
          (fun t' w' => r.digits l a₀ b₀
            (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i' j) := by
        dsimp only [a_rows, D_tilt, Tilt.high] at hsub
        exact hsub
      have hsp_eq : 2 * u = g_tmp.span := rfl
      have hup : g_far.base - (g_far.span / (N_all i' : ℝ)) * 2 ^ d' * j.val =
          s + H_plan + 2 * u * (r.tilt l a₀ b₀ (f l)).slope ⟨i', j⟩ := by
        rw [hsp_eq, htv]
        dsimp [g_far, Gradient.far, g₀, g_tmp]
        ring
      rw [hup]
      exact hsub'
    have hθ_far : ∀ {a : OAI.NumberTheory.Beal.Angle},
        a.η ≤ e → a.η / 2 * g_far.span ≤ g_far.slack := by
      intro a ha
      dsimp [g_far, Gradient.far, g₀]
      linarith [mul_le_mul_of_nonneg_right ha hu_pos]
    obtain ⟨ch0, _, _, _⟩ := cirBuildChart r f a₀ b₀ ha₀ hb₀ i H_f hHf_nn g_far (hN_pos i)
      (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w'))))
      ht_sym h0_sym hg_far_base
      (by
        have hp : (N_all i : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i).ne'
        dsimp [g_far, Gradient.far, g₀]
        rw [mul_assoc, div_mul_cancel₀ _ hp])
      (fun i' => by
        have hp : (0 : ℝ) < N_all i' := by exact_mod_cast hN_pos i'
        dsimp [g_far, Gradient.far, g₀]
        rw [le_div_iff₀ hp]
        have hsj := hs i'
        rw [← hD_eq] at hsj
        dsimp [H_plan, u] at hsj ⊢
        linarith)
      hθ_far h_at C le_rfl
      (fun j w' => foldRes.val i (Finset.mem_univ i) (t.q.work.proj (z j w')))
      (fun j w' => (pureRes i).leafIso ((pureRes i).π₀ (send (z j w') i)))
      (fun j w' => (pureRes i).x (send (z j w') i))
      hTup hLf_eq hPure
    let ch := chartCast (cirArity_root r a₀ b₀ i C) ch0
    have hTraces := ch.recover _ hDesc
    rw [show levelTop H_f 0 = H_f by simp [levelTop]] at hTraces
    exact ⟨ch.D, ch.finite, ch.p, ch.tuple, hTraces.ready, hTraces.raw⟩
  have hBack : ∀ (W : World L.series) (z : W.Val fun _ => t.q.work.Y),
      m_inst.solid.r.Pins (D_tilt.back s H_plan u) W z →
      ∀ i : Pool.Places T, (c i).Back H_plan z := by
    intro W z hz i
    have _ := Local.domain (r.ctx.divides i) (r.ctx.simple i) r.hn
    have _ := Local.finite (r.ctx.v i)
    have hassigns := @World.Sees.assigns _ _ _ W
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).Y)
      (fun _ => ((fleet.work.join foldRes.R).join t.q.work).env) z
      (fun _ => t.q.work.fin) (fun _ => t.q.work.ne) m_inst.solid.r.U hz.1
    obtain ⟨ht_sym, h0_sym⟩ := hproj_tz hassigns
    obtain ⟨hPR_aux, hsend_seen⟩ := hseen W (fun j w' => z j w') hz.1
    obtain ⟨_, hfold_seen⟩ := (sees_steps fleet.work foldRes.R).mp hPR_aux
    have hTup := foldRes.sees L W (fun j w' => t.q.work.proj (z j w')) hfold_seen i (Finset.mem_univ i)
    have hPure := (pureRes i).sees W (fun j w' => send (z j w') i) (hsend_seen i)
    have hLf_eq : ∀ j u' (l' : ↥(Finset.univ : Finset (Leaves J₀ Z))),
        (pureRes i).leafIso ((pureRes i).π₀ (send (z j u') i)) l' =
          r.digits l'.1 a₀ b₀ (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j u'))) l'.1) i :=
      fun j u' l' => hsend_digits (z j u') i l'
    let g_back := (g₀ i).back H_plan
    have hg_back_base : g_back.base ≤ H_f := by
      dsimp [g_back, Gradient.back, g₀]
      exact hsH_Hf
    have hg_back_span : g_back.step * (N_all i : ℝ) = g_back.span := by
      have hp : (N_all i : ℝ) ≠ 0 := by exact_mod_cast (hN_pos i).ne'
      dsimp [g_back, Gradient.back, g₀]
      exact div_mul_cancel₀ u hp
    have hθ_back : ∀ {a : OAI.NumberTheory.Beal.Angle},
        a.η ≤ e → a.η / 2 * g_back.span ≤ g_back.slack :=
      fun ha => mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) hu_pos
    have h_at : ∀ (l : Leaves J₀ Z) (d' : ℕ), portion l = 1 / (2 : ℝ) ^ d' →
        ∀ j : Fin (Pool.Kit.extent l T n d_kit a₀ b₀ i),
          W.At (Cone.up (g_back.base - g_back.span + g_back.step * 2 ^ d' * j.val))
            (fun t' w' => r.digits l a₀ b₀
              (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i j) := by
      intro l d' hw' j
      have hsub := hz.2 ⟨l, ⟨i, j⟩⟩
      have htv := r.tilt_value l a₀ b₀ (f l) i j g_back d' (Pool.Kit.unit_length l hw' i hg_back_span)
      have hsub' : W.At (Cone.up (s + H_plan - u * (r.tilt l a₀ b₀ (f l)).slope ⟨i, j⟩))
          (fun t' w' => r.digits l a₀ b₀
            (fleet.work.proj (foldRes.R.proj (t.q.work.proj (z t' w'))) l) i j) := by
        dsimp only [a_rows, D_tilt, Tilt.back] at hsub
        exact hsub
      have hsp_eq : u = g_back.span := rfl
      have hup : g_back.base - g_back.span + g_back.step * 2 ^ d' * j.val =
          s + H_plan - u * (r.tilt l a₀ b₀ (f l)).slope ⟨i, j⟩ := by
        rw [hsp_eq, htv]
        dsimp [g_back, Gradient.back, g₀]
        ring
      rw [hup]
      exact hsub'
    obtain ⟨p_t, hRis, hLnk⟩ := cirBuildRising r f a₀ b₀ i H_f hHf_nn g_back (hN_pos i)
      (fun j w' => fleet.work.proj (foldRes.R.proj (t.q.work.proj (z j w'))))
      ht_sym h0_sym hg_back_base hg_back_span hθ_back h_at C le_rfl
      (fun j w' => foldRes.val i (Finset.mem_univ i) (t.q.work.proj (z j w')))
      (fun j w' => (pureRes i).leafIso ((pureRes i).π₀ (send (z j w') i)))
      (fun j w' => (pureRes i).x (send (z j w') i))
      hTup hLf_eq hPure
    have hRis_root := rising_cast (cirArity_root r a₀ b₀ i C) hRis
    have hLnk_root := linked_fieldEval_cast ((r.site i).s.base (hN_pos i))
      (cirArity_root r a₀ b₀ i C) hLnk
    rw [show levelTop H_f 0 = H_f by simp [levelTop]] at hLnk_root
    exact ⟨cirTupleD r a₀ b₀ i C, cirTupleD_fintype r a₀ b₀ i C, p_t, _, hRis_root, hLnk_root⟩
  let plan : m_inst.Plan ha_rows D_tilt c
      (extendRead foldRes.R
        (Test.read L (fleet.work.aux + Prior.outputs uQ (Prior.vector_typed fleet))))
      G_forest u H_plan :=
    { positive := by positivity
      width := hu_pos
      shift := hshift
      base := fun _ => rfl
      common := fun _ => rfl
      visible := fun i => by dsimp [c, g₀]; linarith [hsH_Hf, h1_nn]
      headroom := fun i => by dsimp [c, g₀, H_plan]; linarith
      literal := hLiteral
      clean := hClean
      paired := hPaired
      far := hFar
      back := hBack }
  let x_loss := ∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H C
  have hx_eq : x_loss = ∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H (F₀.D PUnit.unit) := rfl
  let M_charge := J.mass * H * r.ctx.logSize N_all
  let y_loss := J.mass * ((D_max : ℝ) * e * u) * r.ctx.logSize N_all
  have hy_eq : y_loss = J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
      r.ctx.logSize N_all := by
    simp only [y_loss, hD_eq, u]
  have hGlow_eq : G_forest.low - Q.base = M_charge - x_loss := by
    rw [hGlow]
    have hmass_sum : (∑ i : Pool.Places T,
        Erdos137.Scalar.Frame.Cold.Prior.mass J (N_all i) (Local.FieldAt (r.ctx.v i)) H) = M_charge :=
      sum_mass_eq_logSize r a₀ b₀ J H
    simp only [Finset.sum_sub_distrib, hmass_sum, x_loss]
  have hCharge_eq : Carry.charge a_rows (fun _ => H_plan) = M_charge + y_loss := by
    have hce := multiLeaf_charge_eq_logSize r f hf_mass a₀ b₀ H_plan
    dsimp only [M_charge, y_loss, H_plan]
    rw [hce]
    ring
  have hQerr_le : Q.err ≤ pureCoeffSum * Real.exp (-ℓ_pg / 4) := by
    rw [hQerr, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (pureRes i).err_le
  have hErr_tot : 4 * x_loss + 3 * y_loss + 6 * fleet.work.err + 7 * foldRes.R.err + 7 * Q.err ≤
      4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        r.ctx.logSize N_all) +
      6 * fleet.work.err + ε_aux := by
    have h7R : 7 * foldRes.R.err ≤ ε_aux / 2 := by
      have h1 := foldRes.err_le
      dsimp only [ringCoeffSum] at hℓ_ring_bound
      linarith [mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 7)]
    have h7Q : 7 * Q.err ≤ ε_aux / 2 := by
      linarith [mul_le_mul_of_nonneg_left hQerr_le (by norm_num : (0 : ℝ) ≤ 7)]
    rw [hx_eq, hy_eq] at *
    linarith
  have hGlow_bound : M_charge - x_loss ≤ G_forest.low - Q.base := by linarith [hGlow_eq]
  have hCharge_bound : Carry.charge a_rows (fun _ => H_plan) ≤ M_charge + y_loss := by
    linarith [hCharge_eq]
  exact goodOpening_pack foldRes.R (∀ i : Pool.Places T, (pureRes i).X₀)
    (Env.pi fun i => (pureRes i).A₀) Q e_total t m_inst (Pool.Places T) c a_rows ha_rows
    D_tilt G_forest u H_plan x_loss y_loss plan hGlow_bound hCharge_bound hErr_tot

/-- Multi-leaf `initial_net` lower bound on `(Prior.page (multiLeafFleet r F₀ a₀ b₀) 0 0)` via
`initial_net` (`ScalarFrameCarryLive.lean:200`). -/
theorem multiLeaf_initial_net {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (hf_mass : ∀ l : Leaves J₀ Z, (f l).mass = J.mass)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {s H ε_aux : ℝ} (hs_nn : 0 ≤ s) (hH : 0 ≤ H) (he0 : 0 ≤ e) (hε_aux : 0 < ε_aux)
    (hs : ∀ i : Pool.Places T,
      2 * (H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ s)
    (hHf : s + H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2) + s / 2 ≤ H_f) :
    let _ := multiLeafInput_finite r a₀ b₀
    let _ := multiLeafInput_nonempty r a₀ b₀
    let fleet := multiLeafFleet r F₀ a₀ b₀
    let p₀ := Prior.page fleet 0 0
    let uQ := Context.ask K PUnit.{1} n J (multiLeaf_uMod r a₀ b₀) H
    let M := J.mass * H * r.ctx.logSize (poolKit_fullExtent r a₀ b₀)
    let δ :=
      4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
      6 * fleet.work.err + ε_aux
    M - δ ≤ p₀.net B₀ uQ := by
  have _ := multiLeafInput_finite r a₀ b₀
  have _ := multiLeafInput_nonempty r a₀ b₀
  exact initial_net (multiLeafFleet r F₀ a₀ b₀)
    (Context.ask K PUnit.{1} n J (multiLeaf_uMod r a₀ b₀) H)
    (multiLeaf_goodOpening B₀ r F₀ hf_mass ha₀ hb₀ hs_nn hH he0 hε_aux hs hHf)

/-! ### Part 4: `Env.pi` Product Lifts (`multiLeaf_pi_page`, `multiLeaf_pi_net`, `multiLeaf_pi_lowerStart`, `multiLeaf_pi_sheet_start`) -/

/-- Single-coordinate start page for deterministic `multiLeafFleet`. -/
def multiLeaf_startPage {K S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) : Prior.Page K PUnit.{1} n J :=
  let _ := multiLeafInput_finite r a₀ b₀
  let _ := multiLeafInput_nonempty r a₀ b₀
  Prior.page (multiLeafFleet r F₀ a₀ b₀) 0 0

/-- Deterministic `Env.pi` coordinate-product `Page K Q' n J` built from `multiLeafFleet`. -/
def multiLeaf_pi_page {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) : Prior.Page K Q' n J :=
  reindexPage (Equiv.prodPUnit Q').symm (pagePi fun _ : Q' => multiLeaf_startPage r F₀ a₀ b₀)

private theorem multiLeaf_pi_page_outputs_eq {K Q' S₁ : Type} [Field K] [NumberField K]
    [IsGalois ℚ K] [Fintype Q']
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (a₀ b₀ : ℕ) (uMod : Fin n → ℕ) (H : ℝ) :
    Prior.outputs (Context.ask K Q' n J uMod H)
        (multiLeaf_pi_page (Q' := Q') r F₀ a₀ b₀).typed =
      testPi (fun _ : Q' =>
        Prior.outputs (Context.ask K PUnit.{1} n J uMod H)
          (multiLeaf_startPage r F₀ a₀ b₀).typed) := by
  have _ := multiLeafInput_finite r a₀ b₀
  have _ := multiLeafInput_nonempty r a₀ b₀
  unfold Prior.outputs testPi
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_sum, Fintype.sum_prod_type, @Finset.univ_unique PUnit.{1}, Finset.sum_singleton]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (WindowPrice.Test.pull (localPi (fun _ : Q' => (multiLeaf_startPage r F₀ a₀ b₀).env) q))
    (WindowPrice.Test.tap _ H)
  have hpull : ∀ {X Y : Type} {A : Cone.Env X} {E : Cone.Env Y} {g' : Y → X} (hg' : E.Local A g')
      (tp : Tap K A) (t : ℝ),
      (WindowPrice.Test.pull hg') (WindowPrice.Test.tap tp t) = WindowPrice.Test.tap (tp.pull hg') t :=
    fun _ _ _ => rfl
  rw [hpull]
  exact congrArg (fun z => WindowPrice.Test.run (.tap z) H) (Tap.ext rfl rfl rfl)

private theorem testPi_add {K ι : Type} [Field K] [Fintype ι] {X : ι → Type}
    {A : ∀ i, Cone.Env (X i)} (t₁ t₂ : ∀ i, WindowPrice.Test K (A i)) :
    testPi t₁ + testPi t₂ = testPi (fun i => t₁ i + t₂ i) := by
  unfold testPi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (WindowPrice.Test.pull (localPi A i)).map_add (t₁ i) (t₂ i) |>.symm

/-- `Env.pi` product net lower bound for `multiLeaf_pi_page`. -/
theorem multiLeaf_pi_net {K Q' S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory] [Fintype Q']
    (B₀ : WindowPrice.System K)
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z n d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z n d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} n e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (hf_mass : ∀ l : Leaves J₀ Z, (f l).mass = J.mass)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {s H ε_aux : ℝ} (hs_nn : 0 ≤ s) (hH : 0 ≤ H) (he0 : 0 ≤ e) (hε_aux : 0 < ε_aux)
    (hs : ∀ i : Pool.Places T,
      2 * (H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ s)
    (hHf : s + H + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2) + s / 2 ≤ H_f) :
    let fleet := multiLeafFleet r F₀ a₀ b₀
    let p_pi := multiLeaf_pi_page (Q' := Q') r F₀ a₀ b₀
    let uQ := Context.ask K Q' n J (multiLeaf_uMod r a₀ b₀) H
    let δ :=
      4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i H (F₀.D PUnit.unit)) +
      3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s / 2)) *
        r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
      6 * fleet.work.err + ε_aux
    J.mass * H * Real.log (Nat.card (Q' → r.ctx.Global r.hn (poolKit_fullExtent r a₀ b₀))) -
        (Fintype.card Q' : ℝ) * δ ≤
      p_pi.net B₀ uQ := by
  intro fleet p_pi uQ δ
  have _ := multiLeafInput_finite r a₀ b₀
  have _ := multiLeafInput_nonempty r a₀ b₀
  let uMod := multiLeaf_uMod r a₀ b₀
  let p_coord := multiLeaf_startPage r F₀ a₀ b₀
  let uQ_coord := Context.ask K PUnit.{1} n J uMod H
  let M_c := J.mass * H * r.ctx.logSize (poolKit_fullExtent r a₀ b₀)
  have hGood := multiLeaf_goodOpening B₀ r F₀ hf_mass ha₀ hb₀ hs_nn hH he0 hε_aux hs hHf
  have hOpen_coord : ∀ q : Q',
      Opening B₀ (p_coord.marker + Prior.outputs uQ_coord p_coord.typed) (p_coord.base + M_c - δ) :=
    fun _ => initial_opening fleet uQ_coord hGood
  have hCost_pi := opening_cost_pi B₀
    (fun _ : Q' => p_coord.marker + Prior.outputs uQ_coord p_coord.typed) _ hOpen_coord
  have harg : p_pi.marker + Prior.outputs uQ p_pi.typed =
      testPi (fun _ : Q' => p_coord.marker + Prior.outputs uQ_coord p_coord.typed) := by
    have ho :
        (Prior.outputs uQ p_pi.typed : WindowPrice.Test K (Env.pi fun _ : Q' => p_coord.env)) =
          testPi (fun _ : Q' => Prior.outputs uQ_coord p_coord.typed) :=
      multiLeaf_pi_page_outputs_eq (Q' := Q') r F₀ a₀ b₀ uMod H
    show (testPi (fun _ : Q' => p_coord.marker) : WindowPrice.Test K (Env.pi fun _ : Q' => p_coord.env)) +
        (Prior.outputs uQ p_pi.typed : WindowPrice.Test K (Env.pi fun _ : Q' => p_coord.env)) = _
    rw [ho]
    exact testPi_add _ _
  have hcost_eq :
      B₀.C.cost (p_pi.marker + Prior.outputs uQ p_pi.typed) =
        B₀.C.cost (testPi (fun _ : Q' => p_coord.marker + Prior.outputs uQ_coord p_coord.typed)) := by
    rw [harg]
    rfl
  rw [← hcost_eq] at hCost_pi
  have hp_base : p_pi.base = ∑ _ : Q', p_coord.base := rfl
  unfold Page.net
  rw [Context.card_all r.ctx r.hn (poolKit_fullExtent r a₀ b₀) Q']
  have hsum_eq : (∑ _ : Q', (p_coord.base + M_c - δ)) =
      p_pi.base + (Fintype.card Q' : ℝ) * M_c - (Fintype.card Q' : ℝ) * δ := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hp_base]
  rw [hsum_eq] at hCost_pi
  have hgoal : J.mass * H * ((Fintype.card Q' : ℝ) * r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) -
      (Fintype.card Q' : ℝ) * δ ≤
      B₀.C.cost (p_pi.marker + Prior.outputs uQ p_pi.typed) - p_pi.base := by
    dsimp only [M_c] at hCost_pi
    linarith
  exact hgoal

/-- Deterministic `Env.pi` packet midpoint lower bound (`LowerStart`-compatible) for
`multiLeaf_pi_page`, bypassing `Factory.run`. -/
theorem multiLeaf_pi_lowerStart {K Λ S₁ : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    [Profiles] [Bose] [Degree.SegreTheory]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J₀ : Type} [Fintype J₀]
    {Z G n b d_kit : ℕ} {C_kit ε_kit : ℝ} (r : Pool.Kit T v J₀ Z b d_kit C_kit ε_kit)
    {e H_f : ℝ} {f : Leaves J₀ Z → Sector} {J : Sector}
    [Fintype S₁] (F₀ : Factory K S₁ PUnit.{1} b e (fun _ => H_f) portion (fun l _ => f l) 0 univ J)
    (hf_mass : ∀ l : Leaves J₀ Z, (f l).mass = J.mass)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (W : WindowPrice.System K)
    {α β σ : Type} (C : Menu K α β σ G n) (k : Λ → ℕ) (top base0 ζ s_open ε_aux : ℝ)
    [NeZero b] [NeZero n] (hJ : 0 < J.mass) (hs_nn : 0 ≤ s_open) (htop : 0 ≤ top)
    (he0 : 0 ≤ e) (hε_aux : 0 < ε_aux)
    (hs : ∀ i : Pool.Places T,
      2 * (top + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2)) *
        (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ s_open)
    (hHf : s_open + top + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2) +
      s_open / 2 ≤ H_f)
    (l : Λ) [NeZero (k l)]
    (hm_div : ∀ j : Fin b, k l ∣ multiLeaf_uMod r a₀ b₀ j)
    (hmarg :
      let δ :=
        4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i top (F₀.D PUnit.unit)) +
        3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2)) *
          r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
        6 * (multiLeafFleet r F₀ a₀ b₀).work.err + ε_aux
      Joint.scale G n b J.mass * (base0 + (top / 2) * C.slope 1 - ζ) +
          (Fintype.card (Fin G → Fin n) : ℝ) * δ ≤
        J.mass * (top / 2) *
          ((Fintype.card (Fin G → Fin n) : ℝ) * r.ctx.logSize (poolKit_fullExtent r a₀ b₀))) :
    -ζ ≤ Packets.error W
      (packet (fun _ => Cut.full J) (fun _ => le_rfl)
        (multiLeaf_pi_page (Q' := Fin G → Fin n) r F₀ a₀ b₀) k top J.mass
        (fun m => base0 + top * Packets.prefixRate K (k m)))
      l (C.slope (k l)) (top / 2) := by
  let ext := poolKit_fullExtent r a₀ b₀
  let uMod := multiLeaf_uMod r a₀ b₀
  let p₀ := multiLeaf_pi_page (Q' := Fin G → Fin n) r F₀ a₀ b₀
  let uQ := Context.ask K (Fin G → Fin n) b J uMod top
  have hm : r.ctx.Moduli ext uMod :=
    Pool.valid r.closed r.he r.hf r.label_eq
      (Pool.denom J₀ Z * a₀) (Pool.denom J₀ Z * b₀) r.hd
  have hu_ne : ∀ j : Fin b, uMod j ≠ 0 :=
    fun j => (Pool.width_pos (K := K) (T := T) (v := v) (n := b)
      (d := Pool.denom J₀ Z * d_kit) (a := Pool.denom J₀ Z * a₀) (b := Pool.denom J₀ Z * b₀) j).ne'
  have : Finite (r.ctx.Global r.hn ext) := r.ctx.finite r.hn ext
  obtain ⟨φ, hφ, hφ_eq⟩ := r.ctx.first r.hn ext hm hm_div (Fin G → Fin n)
  let unflat : ((Fin G → Fin n) × Fin b → 𝓞 K) → ((Fin G → Fin n) → Shadow.Vec K b) :=
    fun z q j => z (q, j)
  let f_flat : ((Fin G → Fin n) × Fin b → 𝓞 K) → ((Fin G → Fin n) → r.ctx.Global r.hn ext) :=
    fun z => r.ctx.all r.hn ext (Fin G → Fin n) (unflat z)
  have hφ_flat : ∀ z i, φ (f_flat z) i = modO (k l) (z i) := fun z i => hφ_eq (unflat z) i
  have hf_eq : f_flat ∘ (Prior.flat ∘ p₀.value) =
      r.ctx.all r.hn ext (Fin G → Fin n) ∘ p₀.value := rfl
  have hnet := multiLeaf_pi_net (Q' := Fin G → Fin n) W r F₀ hf_mass ha₀ hb₀
    hs_nn htop he0 hε_aux hs hHf
  let δ :=
    4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i top (F₀.D PUnit.unit)) +
    3 * (J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2)) *
      r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
    6 * (multiLeafFleet r F₀ a₀ b₀).work.err + ε_aux
  have hS_cost :
      (p₀.base - (Fintype.card (Fin G → Fin n) : ℝ) * δ) +
        J.mass * top * Real.log (Nat.card ((Fin G → Fin n) → r.ctx.Global r.hn ext)) ≤
      W.C.cost (p₀.marker + Prior.outputs uQ p₀.typed) := by
    dsimp only [uQ, p₀, uMod, ext, δ] at hnet ⊢
    unfold Page.net at hnet
    linarith
  have hread : ∀ L : ScaledModel W.v₀ 0,
      (p₀.marker + Prior.outputs uQ p₀.typed).read L ≤
        p₀.marker.read L ⊔
          Read.tap (Cone.up top) (fun _ => f_flat ∘ (Prior.flat ∘ p₀.value)) := by
    intro L
    rw [Test.read_add, hf_eq]
    exact sup_le_sup_left
      (coded_le p₀.typed (r.ctx.all r.hn ext (Fin G → Fin n)) uQ (r.ctx.coded r.hn ext hm hu_ne))
      (p₀.marker.read L)
  refine packetsError_midpoint_of_calibrated W (fun _ => Cut.full J) (fun _ => le_rfl)
    (fun _ => rfl) p₀ C k top J.mass base0 ζ hJ htop rfl l f_flat φ hφ hφ_flat
    (p₀.marker + Prior.outputs uQ p₀.typed) hread hS_cost ?_
  rw [Context.card_all r.ctx r.hn ext (Fin G → Fin n)]
  dsimp only [ext, δ] at hmarg ⊢
  linarith

/-- Concrete `Sheet.Seed.start` lower bound (`UpChebPriceFinish.lean:102`) for `multiLeaf_pi_page`
(`S.B.J × I` coordinate product), bypassing `Factory.run`. -/
theorem multiLeaf_pi_sheet_start {E S₁ : Type} [Field E] [NumberField E] {I : Type} [Fintype I]
    {X Z G M : ℕ} [IsGalois ℚ E] [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M} {t : ℝ}
    {V U : I → Actual E} {fee : I → ℝ} {D : ∀ i, Erdos137.Up.LeafData hζ t X Z (V i) (fee i)}
    {A : Erdos137.Up.Arrangement hζ V U fee D}
    [Profiles] [Bose] [Degree.SegreTheory]
    (S : Sheet A G) (W : WindowPrice.System E)
    {T : Finset (FinPlace E)} {v : FinPlace E} {J₀ : Type} [Fintype J₀]
    {Z₀ d₀ : ℕ} {C₀ ε₀ : ℝ} (r : Pool.Kit T v J₀ Z₀ (Erdos137.Up.Calendar.batch G) d₀ C₀ ε₀)
    {e H_f : ℝ} {f : Leaves J₀ Z₀ → Sector}
    [Fintype S₁]
    (F₀ : Factory E S₁ PUnit.{1} (Erdos137.Up.Calendar.batch G) e (fun _ => H_f)
      portion (fun l _ => f l) 0 univ S.J)
    (hf_mass : ∀ l : Leaves J₀ Z₀, (f l).mass = S.J.mass)
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    {s_open ε ε_aux : ℝ} (hs_nn : 0 ≤ s_open) (he0 : 0 ≤ e) (hε_aux : 0 < ε_aux)
    (hs : ∀ i : Pool.Places T,
      2 * ((G : ℝ) ^ 250 + (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2)) *
        (poolKit_fullExtent r a₀ b₀ i : ℝ) ≤ s_open)
    (hHf : s_open + (G : ℝ) ^ 250 +
      (circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2) + s_open / 2 ≤ H_f)
    (hε :
      (Fintype.card (S.B.J × I) : ℝ) *
        (4 * (∑ i : Pool.Places T, cirFallSum r a₀ b₀ i ((G : ℝ) ^ 250) (F₀.D PUnit.unit)) +
        3 * (S.J.mass * ((circuitMaxDepth (F₀.D PUnit.unit) : ℝ) * e * (s_open / 2)) *
          r.ctx.logSize (poolKit_fullExtent r a₀ b₀)) +
        6 * (multiLeafFleet r F₀ a₀ b₀).work.err + ε_aux) ≤ ε) :
    let uQ := Context.ask E (S.B.J × I) (Erdos137.Up.Calendar.batch G) S.J
      (multiLeaf_uMod r a₀ b₀) ((G : ℝ) ^ 250)
    let root := multiLeaf_pi_page (Q' := S.B.J × I) r F₀ a₀ b₀
    S.J.mass * (G : ℝ) ^ 250 *
        Real.log (Nat.card ((S.B.J × I) → r.ctx.Global r.hn (poolKit_fullExtent r a₀ b₀))) ≤
      root.net W uQ + ε := by
  intro uQ root
  dsimp only [uQ, root]
  have hnet := multiLeaf_pi_net (Q' := S.B.J × I) W r F₀ hf_mass ha₀ hb₀
    hs_nn (by positivity) he0 hε_aux hs hHf
  dsimp only at hnet
  linarith

end

end Erdos137.FinalOpen

#print axioms Erdos137.FinalOpen.partsJ_mass
#print axioms Erdos137.FinalOpen.partsLeafSectors_mass
#print axioms Erdos137.FinalOpen.partsCircuit
#print axioms Erdos137.FinalOpen.cirArity_spec
#print axioms Erdos137.FinalOpen.multiLeafFleet
#print axioms Erdos137.FinalOpen.multiLeafFleet_robust
#print axioms Erdos137.FinalOpen.multiLeafFleet_verified
#print axioms Erdos137.FinalOpen.multiLeafFleet_portable
#print axioms Erdos137.FinalOpen.multiLeafFleet_err_le
#print axioms Erdos137.FinalOpen.cirCompilePure
#print axioms Erdos137.FinalOpen.cirCompileTuple
#print axioms Erdos137.FinalOpen.cirTupleFold
#print axioms Erdos137.FinalOpen.multiLeaf_charge_eq_logSize
#print axioms Erdos137.FinalOpen.multiLeaf_goodOpening
#print axioms Erdos137.FinalOpen.multiLeaf_initial_net
#print axioms Erdos137.FinalOpen.multiLeaf_pi_page
#print axioms Erdos137.FinalOpen.multiLeaf_pi_net
#print axioms Erdos137.FinalOpen.multiLeaf_pi_lowerStart
#print axioms Erdos137.FinalOpen.multiLeaf_pi_sheet_start
