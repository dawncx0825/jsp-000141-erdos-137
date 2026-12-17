import UpTensorLetterEnds
import UpTensorJoinInstall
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
    (m : Q → P → 𝓞 K) (r : R → Query K (Q → Vec K n) J)


variable (F : Fleet A (before f p) e H weight I d T J univ)
  (G : Fleet (A.prod (alphabet s S)) (after s f p) e H weight I d T J univ)

set_option maxHeartbeats 1800000 in
theorem rowTransition [Profiles] [IsGalois ℚ K] [NeZero n]
    {w : FinPlace K} {ix' : ι → Type} [∀ i, Fintype (ix' i)] (s' : ∀ i, Step w (ix' i))
    (B : WindowPrice.System K)
    (D : Q → Circuit K P n e weight I d T J)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hc : Twins F G D ht)
    (hm : ∀ q l i, m q l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, (r j).m = 0 ∨ ¬ v.resPrime.val ∣ (r j).m) (hr : ∀ j, (r j).t ≤ ht)

    (rows : ∀ j, OnRow (fun q => ∏ l ∈ T, m q l) (r j))
    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ log v.resPrime.val + gap j i) :
    (page F (Track.archive (tracks s S f h j g bands top)) (capacity S j bands top)).net B r ≤
      (page G (Track.archive (tracks s' S (enlarge s f) (typed s S f h)
        (index s C j) (action s C g) (intervals s C bands) (heights s C top)))
        (capacity S (index s C j) (intervals s C bands) (heights s C top))).net B r +
      (F.work.err + Track.surcharge (tracks s S f h j g bands top) v κ +
        κ * ((Track.archive (tracks s S f h j g bands top)).fee / v.place.weight) + ∑ j, ∑ i, (S j).mass*t*gap j i)  := by
  rw [rollover,capacity_add]
  rw [page_net,page_net]
  refine rowAdvance F G D r m _ (updates s S f h j g bands top) _ (bank s S) B
    (Jets.lower K (Jets.prisms K)) hk hu ht₀ hc ?_ ?_ hr ?_
  · refine ⟨hl,separate s S f h C,hh,?_⟩
    intro l _ q
    refine ⟨fun y i => (s (p q l i)).lift (y (p q l i)),fun z i => ?_⟩
    rw [after,enlarge,Step.put,before,hm q l i,add_sub_cancel_left]
  · intro b
    obtain ⟨q,hq⟩ := rows b
    refine ⟨q,test_allowed (m q) T _ ?_ (ha b),hq⟩
    intro l _
    rw [hm q l 0]
    exact Step.factor_dvd _
  rw [bank_price s S B C.f ht₀,add_sub_cancel_left]
  exact receipt_bound s S C ht₀ gap hgap
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior

#print axioms Erdos137.Scalar.Frame.Cold.Prior.Alphabet.rowTransition
