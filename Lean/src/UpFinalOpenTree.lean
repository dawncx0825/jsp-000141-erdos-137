import ScalarFrameCarryProjection
import ScalarFrameCarryInstall
import ScalarFrameCarryHeights
import ScalarFrameCarryKit

namespace Erdos137.FinalOpen

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone NumberField Finset
open Erdos137.Scalar.Frame.Cold Erdos137.Scalar.Frame.Cold.Shadow
open Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Prior.Carry
open scoped Classical BigOperators

noncomputable section
set_option autoImplicit false

/-- A depth-0 presentation and `RingTree.seed` witness for a single finite-field
coordinate factor `Fin 1 → F` over sector `I`. -/
structure LeafPresentation {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (F : Type) [Field F] [Finite F] (I : Cone.Sector) (s t : ℝ) where
  stage : Shadow.Stage K (Env.atom I (Fin 1 → F))
  pres : Presentation stage L s (⊥ : Read L.series (fun _ => Env.atom I (Fin 1 → F)))
  isOver : pres.Over id
  tree : RingTree L F (⊥ : Read L.series (fun _ => Env.atom I (Fin 1 → F))) id I t stage.base 0
  base_eq : stage.base = 0
  err_eq : stage.err = 0

/-- Construct the depth-0 leaf presentation `(Shadow.Stage.start, Presentation.start_over,
RingTree.seed)` for any finite field `F` at sector `I` and height `t ≥ 0`. -/
def fieldFactor_leaf {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (F : Type) [Field F] [Finite F] (I : Cone.Sector) (s t : ℝ) (ht : 0 ≤ t) :
    LeafPresentation L F I s t where
  stage := Shadow.Stage.start K (Env.atom I (Fin 1 → F))
  pres := Presentation.start L s (Env.atom I (Fin 1 → F))
  isOver := Presentation.start_over L s (Env.atom I (Fin 1 → F))
  tree := RingTree.seed (n := 1) I t ht
  base_eq := rfl
  err_eq := rfl

/-- Construct a depth-0 `LeafPresentation` for every coordinate index
`u : (r.letters l a₀ b₀ S).ι` of a `Pool.Kit` carrying finite residue field
`Local.FieldAt (r.ctx.v u.1)`.

Note on `PureGate.realized_over`:
`PureGate.realized_over` (`ScalarFrameCarryProjection.lean:100`) constructs internal
`RingTree.gate` nodes with dimension doubling `n ↦ 2 * n`, polynomial convolution
readouts `PureGate.readout` (`ScalarFrameCarryPureGate.lean:50`) involving `Shadow.place`
`Fresh` variables, and `fall` error overhead (`ScalarFramePriorRing.lean:19`).
By contrast, `Pool.Kit.letters` (`ScalarFrameCarryHeights.lean:181`) decomposes
`Pool.Kit.Symbols` into `(i : Pool.Places T) × Fin (Pool.Kit.extent l T n d a₀ b₀ i)`
single-digit residue coordinates (`n = 1`) over `Local.FieldAt (r.ctx.v i)` where
`Pool.Kit.extent` need not be a power of 2 and `Presentation.install`
(`ScalarFrameCarryInstall.lean:67`) requires `(c i).clean` fiber injectivity.
Therefore `Pool.Kit` factors use `fieldFactor_leaf` (depth 0 `Presentation.start_over`
+ `RingTree.seed (n := 1)`), while `AngleTree.realize` below provides the full binary-tree
induction via `PureGate.realized_over`. -/
def poolKit_leaf {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    {T : Finset (FinPlace K)} {v : FinPlace K} {J : Type} [Fintype J]
    {Z n d : ℕ} {C ε : ℝ} (r : Pool.Kit T v J Z n d C ε)
    (l : Erdos137.Up.Leaves J Z) (a₀ b₀ : ℕ) (S : Cone.Sector)
    {w : FinPlace K} {κ : ℝ} (L : ScaledModel w κ) (s t : ℝ) (ht : 0 ≤ t)
    (u : (r.letters l a₀ b₀ S).ι) :
    LeafPresentation L (Local.FieldAt (r.ctx.v u.1)) S s t :=
  fieldFactor_leaf L (Local.FieldAt (r.ctx.v u.1)) S s t ht

/-- Inductive binary tree of `Angle`-gated surjective field-projection stages over `F`. -/
inductive AngleTree (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Finite F] : ℕ → ℕ → Cone.Sector → Type 1 where
  | leaf (n : ℕ) (I : Cone.Sector) : AngleTree K F 0 n I
  | node {d n m : ℕ} (a : Angle)
      (g : Shadow.Vec K m →+ (Fin (2 * n) → F)) (hg : Function.Surjective g)
      (H ℓ : ℝ) (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ)
      (left : AngleTree K F d n a.left) (right : AngleTree K F d n a.right) :
      AngleTree K F (d + 1) (2 * n) a.mid

/-- Height admissibility predicate ensuring `s ≤ H` and `t ≤ H` at every internal node
along the `3 * t` scaling chain required by `PureGate.realized_over`. -/
def AngleTree.Valid {K : Type} [Field K] [NumberField K] {F : Type} [Field F] [Finite F] :
    ∀ {d n : ℕ} {I : Cone.Sector}, AngleTree K F d n I → ℝ → ℝ → Prop
  | _, _, _, .leaf _ _, _, _ => True
  | _, _, _, .node _ _ _ H _ _ _ left right, s, t =>
      s ≤ H ∧ t ≤ H ∧ left.Valid s (3 * t) ∧ right.Valid s (3 * t)

/-- Packaged output `(R, Presentation R L s U, Over, RingTree)` of realizing an `AngleTree`. -/
structure TreeRealization {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    (F : Type) [Field F] [Finite F] (n : ℕ) (I : Cone.Sector) (s t : ℝ) where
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
  x : X → Fin n → F
  errBound : ℝ
  isOver : pres.Over π₀
  typed : A.Typed I x
  tree : RingTree L F U x I t stage.base errBound

attribute [instance] TreeRealization.finX TreeRealization.neX
  TreeRealization.finX₀ TreeRealization.neX₀

/-- Binary-tree induction over `AngleTree` using `Presentation.start_over`,
`RingTree.seed`, and `PureGate.realized_over` to construct
`(R, Presentation R L s U, Over, RingTree)` at the root sector `I`. -/
def AngleTree.realize {K : Type} [Field K] [NumberField K]
    {v : FinPlace K} {κ : ℝ} (L : ScaledModel v κ)
    {F : Type} [Field F] [Finite F] :
    ∀ {d n : ℕ} {I : Cone.Sector} (tr : AngleTree K F d n I)
      {s t : ℝ}, 0 ≤ s → 0 ≤ t → tr.Valid s t → TreeRealization L F n I s t
  | _, _, _, .leaf n I, s, t, _, ht, _ =>
      { X := Fin n → F
        A := Env.atom I (Fin n → F)
        X₀ := Fin n → F
        A₀ := Env.atom I (Fin n → F)
        stage := Shadow.Stage.start K (Env.atom I (Fin n → F))
        U := ⊥
        pres := Presentation.start L s (Env.atom I (Fin n → F))
        π₀ := id
        x := id
        errBound := 0
        isOver := Presentation.start_over L s (Env.atom I (Fin n → F))
        typed := fun _ _ h => h le_rfl
        tree := RingTree.seed I t ht }
  | _, _, _, .node a g hg H ℓ hH hℓ left right, s, t, hs, ht, hv =>
      let ht3 : 0 ≤ 3 * t := by linarith
      let lRes := left.realize L hs ht3 hv.2.2.1
      let rRes := right.realize L hs ht3 hv.2.2.2
      let hEx := PureGate.realized_over g hg lRes.typed rRes.typed hH hℓ
        lRes.pres rRes.pres lRes.isOver rRes.isOver ht hv.2.1 hs hv.1 lRes.tree rRes.tree
      let st := PureGate.stage g hg lRes.typed rRes.typed hH hℓ
      { X := st.Y
        A := st.env
        X₀ := lRes.X₀ × rRes.X₀
        A₀ := lRes.A₀.prod rRes.A₀
        stage := hEx.choose
        U := background st lRes.U rRes.U
        pres := hEx.choose_spec.choose
        π₀ := Prod.map lRes.π₀ rRes.π₀ ∘ st.proj
        x := PureGate.readout g hg lRes.typed rRes.typed hH hℓ
        errBound := lRes.errBound + rRes.errBound + fall a _ F t
        isOver := hEx.choose_spec.choose_spec.1
        typed := PureGate.readout_typed g hg lRes.typed rRes.typed hH hℓ
        tree := hEx.choose_spec.choose_spec.2.1 }

/-- Helper assembling an internal `AngleTree.node` directly from the canonical residue
projection `fieldProjection w (2 * n)` and surjectivity `field_onto w (2 * n)`. -/
def AngleTree.fieldNode {K : Type} [Field K] [NumberField K] (w : FinPlace K)
    {d n : ℕ} (a : Angle) (H ℓ : ℝ) (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ)
    (left : AngleTree K (Local.FieldAt w) d n a.left)
    (right : AngleTree K (Local.FieldAt w) d n a.right) :
    AngleTree K (Local.FieldAt w) (d + 1) (2 * n) a.mid :=
  .node a (fieldProjection w (2 * n)) (field_onto w (2 * n)) H ℓ hH hℓ left right

end

end Erdos137.FinalOpen

#print axioms Erdos137.FinalOpen.fieldFactor_leaf
#print axioms Erdos137.FinalOpen.poolKit_leaf
#print axioms Erdos137.FinalOpen.AngleTree.realize
#print axioms Erdos137.FinalOpen.AngleTree.fieldNode
