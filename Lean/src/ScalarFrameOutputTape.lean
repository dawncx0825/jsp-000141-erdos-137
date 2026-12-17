import PriceOpening

namespace Erdos137.Scalar.Frame.Cold.Prior.Output
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Shadow Alphabet
open scoped Classical BigOperators
noncomputable section

/-- Physical records carried through one group of output words. -/
structure Tape (K ι : Type) [Field K] [NumberField K] (S : ι → Sector) (t : ℝ) where
  X : Type
  [finX : Finite X]
  [neX : Nonempty X]
  A : Env X
  f : ι → X → 𝓞 K
  typed : ∀ j, A.Typed (S j) (f j)
  U : Type
  [finU : Fintype U]
  key : U → ι
  act : U → Gal(K/ℚ)
  bands : U → Band
  top : U → ℝ
  low : ∀ b, top b ≤ t

attribute [instance] Tape.finX Tape.neX Tape.finU

/-- A pass contains no query, page or cost hypothesis. The scalar on a leaf
is common to all words and coordinates in this group. -/
structure Pass (K ι : Type) [Field K] [NumberField K] {Q P : Type} {n : ℕ}
    (p : Q → P → Fin n → ι) (t : ℝ) where
  v : FinPlace K
  ix : ι → Type
  [inst : ∀ j, Fintype (ix j)]
  s : ∀ j, Step v (ix j)
  κ : ℝ
  tiles : Tiles s κ t
  pos : 0 < κ
  unit : v.abv (discr K) = 1
  m : P → 𝓞 K
  common : ∀ q l i, m l = (s (p q l i)).factor

attribute [instance] Pass.inst

variable {K ι P Q Z : Type} [Field K] [NumberField K]
    {S : ι → Sector} {t e h : ℝ} {n d : ℕ} {p : Q → P → Fin n → ι}
    {H : Q → ℝ} {I : P → Fin n → Sector} {T : Finset P} {J : Sector}
    {weight : P → ℝ}

def blank {X : Type} [Finite X] [Nonempty X] {A : Env X} (f : ι → X → 𝓞 K)
    (hf : ∀ j, A.Typed (S j) (f j)) (t : ℝ) : Tape K ι S t where
  X := X
  A := A
  f := f
  typed := hf
  U := Empty
  key := initialKeys
  act := initialAction
  bands := initialBands
  top := initialHeights
  low := fun b => b.elim

variable [Fintype ι] (u : Tape K ι S t) (a : Pass K ι p t)

def append : Tape K ι S t where
  X := u.X × Letters a.s
  A := u.A.prod (alphabet a.s S)
  f := enlarge a.s u.f
  typed := Alphabet.typed a.s S u.f u.typed
  U := Tags (U:=u.U) a.s a.tiles
  key := Alphabet.index a.s a.tiles u.key
  act := action a.s a.tiles u.act
  bands := intervals a.s a.tiles u.bands
  top := heights a.s a.tiles u.top
  low := by
    rintro (b|b)
    · exact u.low b
    · exact le_rfl

def gap (j : ι) (i : a.ix j) :=
  ∑ b, (a.tiles.B j i b).len - Real.log a.v.resPrime.val

def spill := ∑ j, ∑ i, (S j).mass*t*gap a j i

def surcharge :=
  Track.surcharge (tracks a.s S u.f u.typed u.key u.act u.bands u.top) a.v a.κ

def oldFee :=
  a.κ * ((Track.archive (tracks a.s S u.f u.typed u.key u.act u.bands u.top)).fee /
    a.v.place.weight)

variable [Fintype Z] [Fintype Q] (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

def current := now S u.f u.typed u.key u.act u.bands u.top p F hs

def bill := F.allowance (Alphabet.before u.f p) + surcharge u a + oldFee u a + spill (S:=S) a

variable {R : Type} (r : R → Query K (Q → Vec K n) J)

set_option maxHeartbeats 1600000 in
theorem advance [Profiles] [Nonempty Q] [NeZero n]
    (B : WindowPrice.System K) (ht : 0 ≤ t)
    (hu : ∀ q, h ≤ levelTop (H q) d)
    (hv : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (hm : ∀ j, (r j).m = 0 ∨ ¬ a.v.resPrime.val ∣ (r j).m)
    (hr : ∀ j, (r j).t ≤ h) :
    Route B r (current u F hs) (current (append u a) F hs) (bill u a F) := by
  let hx := typedBefore S u.f u.typed p hs
  let hy := typedBefore S (enlarge a.s u.f) (Alphabet.typed a.s S u.f u.typed) p hs
  have hc := F.twins hx hy hu
  have hj := transition a.s S u.f u.typed a.tiles u.key u.act u.bands u.top p a.m r
    (F.run hx) (F.run hy) a.s B F.D a.pos a.unit ht hc a.common u.low hv hm hr
    (gap a) (fun j i => by unfold gap; linarith)
  exact ⟨_,hj,add_le_add (add_le_add (add_le_add (F.spec hx).2.2.1 le_rfl) le_rfl) le_rfl⟩

end
end Erdos137.Scalar.Frame.Cold.Prior.Output
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Output.advance
