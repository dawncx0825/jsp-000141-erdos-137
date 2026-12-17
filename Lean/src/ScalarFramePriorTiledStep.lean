import ScalarFramePriorTiles
import ScalarFramePriorJourney
namespace Erdos137.Scalar.Frame.Cold.Prior
open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus WindowPrice Cone NumberField Finset Filter Jets
open scoped Classical BigOperators
noncomputable section
variable {K X : Type} [Field K] [NumberField K] [Finite X] [Nonempty X] {A : Env X}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}

open Real Profile
variable {W : World L.series} {z : W.Val (fun _ => X)} {J : Sector}
  {x a : X → 𝓞 K} {D : Band} {t : ℝ}

open Shadow
variable {ι : Type} [Fintype ι] {ix : ι → Type} [∀ j, Fintype (ix j)]
namespace Alphabet
variable (s : ∀ j, Step v (ix j)) (S : ι → Sector)
  (f : ι → X → 𝓞 K) (h : ∀ j, A.Typed (S j) (f j))
  (C : Tiles s κ t)
  {U : Type} [Fintype U] (j : U → ι) (g : U → Gal(K/ℚ)) (bands : U → Band)
  (top : U → ℝ)

def tracks (b : U) := conjugate s S f h (j b) (g b) (bands b) (top b)

def updates (b : U) :
    (tracks s S f h j g bands top b).Extension (alphabet s S) :=
  extend s S f h (j b) (g b) (bands b) (top b)

omit [Finite X] [Nonempty X] [Fintype ι] in
theorem charge {M : ℝ} (hM : 0 < M) (hk : 0 ≤ κ)
    (hm : ∀ b, M ≤ (bands b).lo) :
    Track.surcharge (tracks s S f h j g bands top) v κ ≤
      (∑ b, (S (j b)).mass) * (κ * log v.resPrime.val / M) := by
  refine surcharge_le _ hM hk hm fun b => ?_
  exact Track.mult_le _ ((s (j b)).factor_conj_dvd (g b))

variable {Q P R : Type} [Fintype Q] [Fintype R] {n : ℕ}
    (p : Q → P → Fin n → ι)
    {e c c' ε ht : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {H : Q → ℝ}
    (m : P → 𝓞 K) (r : R → Query K (Q → Vec K n) J)

def before (q : Q) (l : P) (x : X) (i : Fin n) := f (p q l i) x
def after (q : Q) (l : P) (x : X × Letters s) (i : Fin n) := enlarge s f (p q l i) x

omit [Fintype Q] [Fintype U] [Finite X] [Nonempty X] in
theorem placement (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t) :
    Placement m (before f p) (after s f p) weight T H
      (tracks s S f h j g bands top) (labels s S f h C) := by
  refine ⟨hl,separate s S f h C,hh,?_⟩
  intro l _ q
  refine ⟨fun y i => (s (p q l i)).lift (y (p q l i)),fun z i => ?_⟩
  rw [after,enlarge,Step.put,before,hm q l i,add_sub_cancel_left]

variable (F : Fleet A (before f p) e H weight I d T J univ)
  (G : Fleet (A.prod (alphabet s S)) (after s f p) e H weight I d T J univ)

set_option maxHeartbeats 800000 in
omit [Fintype R] in
theorem journey [Profiles] (B : WindowPrice.System K)
    (D : Q → Circuit K P n e weight I d T J)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hc : Twins F G D ht)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, Allowed (∏ l ∈ T, m l) (r j).m) (hr : ∀ j, (r j).t ≤ ht)
    (hb : c'-c ≤ (∑ j, (S j).mass*t*(Fintype.card (ix j) * log v.resPrime.val)) + ε) :
    Journey B r (page F (Track.archive (tracks s S f h j g bands top)) c)
      (page G (installed (tracks s S f h j g bands top) (updates s S f h j g bands top)
        (labels s S f h C)) c')
      (F.work.err + Track.surcharge (tracks s S f h j g bands top) v κ +
        κ * ((Track.archive (tracks s S f h j g bands top)).fee / v.place.weight) + ε) := by
  refine Journey.advance F G D m _ _ _ (bank s S) hk hu ht₀ hc
    (placement s S f h C j g bands top p m hm hl hh) ha hr ?_
  rw [bank_price s S B C.f ht₀]
  exact hb
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
