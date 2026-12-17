import PricePriorAssembly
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
namespace Assembly
variable {hζ V U fee D A} {P : WindowPrice.System E} {N : ℕ} (p : Assembly P A G N)

structure Prefix (m : ℕ) where
  U₁ : Test E p.A₁
  pureY : U₁.Pure
  ε : ℝ
  δ : ℝ
  R₀ : Type
  Q : Type
  [finR : Fintype R₀]
  [addQ : AddCommGroup Q]
  [finQ : Finite Q]
  r : R₀ → Query E (p.B.J × I → Vec E (batch G)) p.J
  w : Page E (p.B.J × I) (batch G) p.J
  journey : Journey P r w (page p.F (Track.archive p.tracks) (archivedCost p.tracks univ)) δ
  code : (p.B.J × I → Vec E (batch G)) → Q
  φ : Q →+ ((p.B.J × I) × Fin (batch G) → ModO E m)
  surj : Function.Surjective φ
  mod_eq : ∀ z i, φ (code z) i = modO m (Prior.flat z i)
  coded : Coded code r p.T
  start : p.J.mass*p.T*log (Nat.card Q) ≤ w.net P r + ε

attribute [instance] Prefix.finR Prefix.addQ Prefix.finQ
variable {m : ℕ}

def replace (q : p.Prefix m) : Assembly P A G m where
  B := p.B
  e := p.e
  H := p.H
  f := p.f
  J := p.J
  F := p.F
  Y := p.Y
  flatY := p.flatY
  Y₁ := p.Y₁
  A₁ := p.A₁
  U₁ := q.U₁
  pureY := q.pureY
  T := p.T
  s := p.s
  hs := p.hs
  ht := p.ht
  hb := p.hb
  hj := p.hj
  hf := p.hf
  limit := p.limit
  small := p.small
  levels := p.levels
  ids := p.ids
  tracks := p.tracks
  old := p.old
  core := p.core
  old_top := p.old_top
  enlarged_band := p.enlarged_band
  labels := p.labels
  matched := p.matched
  ε := q.ε
  δ := q.δ
  R₀ := q.R₀
  Q := q.Q
  r := q.r
  w := q.w
  journey := q.journey
  code := q.code
  φ := q.φ
  surj := q.surj
  mod_eq := q.mod_eq
  coded := q.coded
  start := q.start

omit [IsTotallyComplex E] in
theorem signals_replace (q : p.Prefix m) : (p.replace q).signals = p.signals := rfl

end Assembly
end
end Erdos137.Price
#print axioms Erdos137.Price.Assembly.signals_replace
