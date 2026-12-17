import ScalarFramePriorReceipts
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


variable {Q P R : Type} [Fintype Q] [Fintype R] {n : ℕ}
    (p : Q → P → Fin n → ι)
    {e c c' ε ht : ℝ} {weight : P → ℝ} {I : P → Fin n → Sector}
    {d : ℕ} {T : Finset P} {H : Q → ℝ}
    (m : P → 𝓞 K) (r : R → Query K (Q → Vec K n) J)


variable (F : Fleet A (before f p) e H weight I d T J univ)
  (G : Fleet (A.prod (alphabet s S)) (after s f p) e H weight I d T J univ)

set_option maxHeartbeats 800000 in
omit [Fintype R] in
theorem paid [Profiles] (B : WindowPrice.System K)
    (D : Q → Circuit K P n e weight I d T J)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hc : Twins F G D ht)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, Allowed (∏ l ∈ T, m l) (r j).m) (hr : ∀ j, (r j).t ≤ ht)

    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ log v.resPrime.val + gap j i) :
    Journey B r (page F (Track.archive (tracks s S f h j g bands top)) c)
      (page G (installed (tracks s S f h j g bands top) (updates s S f h j g bands top)
        (labels s S f h C)) (c + receipt s S C))
      (F.work.err + Track.surcharge (tracks s S f h j g bands top) v κ +
        κ * ((Track.archive (tracks s S f h j g bands top)).fee / v.place.weight) + ∑ j, ∑ i, (S j).mass*t*gap j i)  := by
  apply journey s S f h C j g bands top p m r F G B D hk hu ht₀ hc hm hl hh ha hr
  rw [add_sub_cancel_left]
  exact receipt_bound s S C ht₀ gap hgap
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
