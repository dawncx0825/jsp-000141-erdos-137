import PricePriorRange
import PricePriorMatch
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Relative.Joint Erdos137.Up.Calendar Erdos137.Scalar.Frame.Cold
open Erdos137.Scalar.Frame.Cold.Shadow
open scoped Classical
noncomputable section
attribute [local instance] Signals.fin Signals.ne Signals.enum Signals.inh
attribute [local instance] Erdos137.Relative.Joint.allProfiles
open Erdos137.Scalar.Frame.Cold.Prior
variable {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {X Z G : ℕ}
variable [IsGalois ℚ E] [IsTotallyComplex E] {M : ℕ} [NeZero M] {ζ : E}
  (hζ : IsPrimitiveRoot ζ M) {t : ℝ} (V U : I → Actual E) (fee : I → ℝ)
  (D : ∀ i, LeafData hζ t X Z (V i) (fee i)) (A : Arrangement hζ V U fee D)

variable {hζ V U fee D}
structure Assembly (P : WindowPrice.System E) (A : Arrangement hζ V U fee D) (G N : ℕ) where
  B : Signals I E X Z G
  e : ℝ
  H : B.J × I → ℝ
  f : Parts X Z → Sector
  J : Sector
  F : Group B e H f J
  Y : Stage E F.work.env
  flatY : Y.Flat
  Y₁ : Type
  [finY : Finite Y₁]
  [neY : Nonempty Y₁]
  A₁ : Env Y₁
  U₁ : Test E A₁
  pureY : U₁.Pure
  T : ℝ
  s : ℝ
  hs : s ∈ Set.Icc (0:ℝ) 1
  ht : 0 ≤ T
  hb : 0 ≤ B.H
  hj : J.mass = B.ω₀
  hf : fixed B f
  limit : ∀ j, s*T ≤ s*H j
  small : e < 1
  levels : ∀ i : Parts X Z, ∀ d : ℕ, portion i = 1/(2:ℝ)^d →
    (Calendar.pad G).z ≤ (1-e)^d ∧ levelTop (s*T) d ≤ s*B.H
  ids : Type
  [finId : Fintype ids]
  tracks : ids → Track E B.env
  old : Finset ids
  core : ids → Band
  old_top : ∀ i ∈ old, 0 ≤ (tracks i).height
  enlarged_band : ∀ i ∈ oldᶜ, enlarged (tracks i) (core i) G
  labels : ↥(oldᶜ) ≃ Nominal B hζ V U fee D A
  matched : ∀ i : ↥(oldᶜ), Matches B hζ V U fee D A (trim (tracks i) (core i)) (labels i)
  ε : ℝ
  δ : ℝ
  R₀ : Type
  Q : Type
  [finR : Fintype R₀]
  [addQ : AddCommGroup Q]
  [finQ : Finite Q]
  r : R₀ → Query E (B.J × I → Vec E (batch G)) J
  w : Page E (B.J × I) (batch G) J
  journey : Journey P r w (page F (Track.archive tracks) (archivedCost tracks univ)) δ
  code : (B.J × I → Vec E (batch G)) → Q
  φ : Q →+ ((B.J × I) × Fin (batch G) → ModO E N)
  surj : Function.Surjective φ
  mod_eq : ∀ z i, φ (code z) i = modO N (Prior.flat z i)
  coded : Coded code r T
  start : J.mass*T*log (Nat.card Q) ≤ w.net P r + ε

attribute [instance] Assembly.finY Assembly.neY Assembly.finId Assembly.finR Assembly.addQ Assembly.finQ
namespace Assembly
variable {A : Arrangement hζ V U fee D} {P : WindowPrice.System E} {N : ℕ}
  (p : Assembly P A G N)
def signals := extraSignals p.B p.F p.Y p.flatY p.A₁
def aux (Q₁ : Test E p.signals.env) : Test E p.signals.env :=
  fullAux p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T p.U₁ Q₁
def errors := p.ε + p.δ + (p.F.work.join p.Y).err + edgeBill p.B hζ V U fee D A

omit [IsTotallyComplex E] in
theorem pure {Q₁ : Test E p.signals.env} (hq : Q₁.Pure) : (p.aux Q₁).Pure :=
  full_pure p.B p.F p.Y p.flatY 0 p.tracks p.old N p.T p.U₁ Q₁
    (Test.all_zero _) p.pureY hq
end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.pure
