import ScalarFramePriorRoute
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



variable {Z : Type} [Fintype Z] (F : Factory K Z Q n e H weight I d T J)
    (hs : ∀ q l i, S (p q l i) = I l i)

omit [Finite X] [Nonempty X] [Fintype Q] [Fintype ι] [NumberField K] in
include h hs in
theorem typedBefore : ∀ q l i, A.Typed (I l i) (fun u => before f p q l u i) := by
  intro q l i
  rw [← hs q l i]
  exact h _

def now : Page K Q n J :=
  page (F.run (typedBefore S f h p hs))
    (∑ b, mark ((h (j b)).post (fun y => g b • y)) (bands b) (top b))
    (capacity S j bands top)

set_option maxHeartbeats 1100000 in
omit [Fintype R] in
theorem evolve [Profiles] [Nonempty Q] [NeZero n]
    (B : WindowPrice.System K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hheight : ∀ q, ht ≤ levelTop (H q) d)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, (r j).m = 0 ∨ ¬ v.resPrime.val ∣ (r j).m) (hr : ∀ j, (r j).t ≤ ht)
    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ Real.log v.resPrime.val + gap j i)
    {M : ℝ} (hM : 0 < M) (hband : ∀ b, M ≤ (bands b).lo) :
    Route B r (now S f h j g bands top p F hs)
      (now S (enlarge s f) (typed s S f h) (index s C j) (action s C g) (intervals s C bands)
        (heights s C top) p F hs)
      (F.allowance (before f p) +
        (∑ b, (S (j b)).mass) * (κ * Real.log v.resPrime.val / M) +
        κ * ((Track.archive (tracks s S f h j g bands top)).fee / v.place.weight) +
        ∑ j, ∑ i, (S j).mass*t*gap j i) := by
  let hx := typedBefore S f h p hs
  let hy := typedBefore S (enlarge s f) (typed s S f h) p hs
  have hc := F.twins hx hy hheight
  have hj := transition s S f h C j g bands top p m r (F.run hx) (F.run hy) s B F.D
    hk hu ht₀ hc hm hl hh ha hr gap hgap
  exact ⟨_,hj,add_le_add (add_le_add (add_le_add (F.spec hx).2.2.1
    (charge s S f h j g bands top hM hk.le hband)) le_rfl) le_rfl⟩

end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
