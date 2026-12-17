import ScalarFramePriorAdvance
import ScalarFramePriorCode
namespace Erdos137.Scalar.Frame.Cold.Prior
open Erdos137.Scalar.Frame.Cold.Shadow
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets Profile Real
open scoped Classical BigOperators
noncomputable section
variable {K Q R : Type} [Field K] [NumberField K] [Fintype Q] [Fintype R]
    {n : ℕ} {J : Sector} {B : WindowPrice.System K} {h δ ε : ℝ}

structure Page (K Q : Type) [Field K] [NumberField K] (n : ℕ) (J : Sector) where
  Ω : Type
  [fin : Finite Ω]
  [ne : Nonempty Ω]
  env : Env Ω
  value : Ω → Q → Vec K n
  typed : env.Typed J value
  marker : Test K env
  base : ℝ

attribute [instance] Page.fin Page.ne

def Page.net (p : Page K Q n J) (B : WindowPrice.System K) (r : R → Query K (Q → Vec K n) J) :=
  B.C.cost (p.marker + outputs r p.typed) - p.base

section
variable {X P : Type} [Finite X] [Nonempty X] {A : Env X}
    {e : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector} {d : ℕ} {T : Finset P}
    {x : Q → P → X → Vec K n} {H : Q → ℝ}
    (F : Fleet A x e H weight I d T J univ)
def page (M : Test K A) (c : ℝ) : Page K Q n J where
  Ω := F.work.Y
  env := F.work.env
  value := vector F
  typed := vector_typed F
  marker := M.pull F.work.loc + F.work.aux
  base := F.work.base+c

theorem page_net (M : Test K A) (c : ℝ) (B : WindowPrice.System K)
    (r : R → Query K (Q → Vec K n) J) :
    (page F M c).net B r = amount F r B M c := by
  unfold Page.net amount
  rw [sub_sub]
  rfl
end

inductive Journey (B : WindowPrice.System K) (r : R → Query K (Q → Vec K n) J) :
    Page K Q n J → Page K Q n J → ℝ → Prop where
  | start (u) : Journey B r u u 0
  | join {u w z δ ε} : Journey B r u w δ → Journey B r w z ε → Journey B r u z (δ+ε)
  | advance {X Y P ι ι' : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      [Fintype ι] [Fintype ι'] {A : Env X} {N : Env Y}
      {e c c' ε t h κ : ℝ} {v : FinPlace K} {weight : P → ℝ} {I : P → Fin n → Sector}
      {d : ℕ} {T : Finset P} {H : Q → ℝ}
      {x : Q → P → X → Vec K n} {y : Q → P → X × Y → Vec K n}
      (F : Fleet A x e H weight I d T J univ)
      (G : Fleet (A.prod N) y e H weight I d T J univ)
      (C : Q → Circuit K P n e weight I d T J) (a : P → 𝓞 K)
      (u : ι → Track K A) (q : ∀ i, (u i).Extension N)
      (f : ι' → DigitLabel v κ t (A.prod N)) (b : Bank K N)
      (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht : 0 ≤ t)
      (hc : Twins F G C h) (hp : Placement a x y weight T H u f)
      (ha : ∀ j, Allowed (∏ l ∈ T, a l) (r j).m) (hr : ∀ j, (r j).t ≤ h)
      (hb : c' - c ≤ B.C.cost (b.take t) + ε) :
      Journey B r (page F (Track.archive u) c) (page G (installed u q f) c')
        (F.work.err + Track.surcharge u v κ + κ * ((Track.archive u).fee / v.place.weight) + ε)

theorem Journey.level [Profiles] [IsGalois ℚ K] {u w : Page K Q n J}
    {r : R → Query K (Q → Vec K n) J}
    (lower : Lower K) (hj : Journey B r u w δ) : u.net B r ≤ w.net B r + δ := by
  induction hj with
  | start => simp
  | join _ _ ih ih' => linarith only [ih,ih']
  | advance F G C a u q f b hk hu ht hc hp ha hr hb =>
    rw [page_net,page_net]
    exact Prior.advance F G C r a u q f b B lower hk hu ht hc hp ha hr hb

end
end Erdos137.Scalar.Frame.Cold.Prior
