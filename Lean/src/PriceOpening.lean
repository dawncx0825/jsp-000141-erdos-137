import ScalarFramePriorBudgeted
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

def initialKeys : Empty → ι := Empty.elim
def initialAction : Empty → Gal(K/ℚ) := Empty.elim
def initialBands : Empty → Band := Empty.elim
def initialHeights : Empty → ℝ := Empty.elim

set_option maxHeartbeats 1800000 in
omit [Fintype R] in
theorem launch [Profiles] [Nonempty Q] [NeZero n]
    (F₀ : Fleet A (before f p) e H weight I d T J univ)
    (hrob : Robust F₀.work) (hver : Verified F₀ F.D)
    (B : WindowPrice.System K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hheight : ∀ q, ht ≤ levelTop (H q) d)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, (r j).m = 0 ∨ ¬ v.resPrime.val ∣ (r j).m) (hr : ∀ j, (r j).t ≤ ht)
    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ Real.log v.resPrime.val + gap j i) :
    Journey B r (page F₀ 0 0)
      (now S (enlarge s f) (typed s S f h) (index s C initialKeys) (action s C initialAction)
        (intervals s C initialBands) (heights s C initialHeights) p F hs)
      (F₀.work.err + ∑ j, ∑ i, (S j).mass*t*gap j i) := by
  let hx := typedBefore S f h p hs
  let hy := typedBefore S (enlarge s f) (typed s S f h) p hs
  have hc : Twins F₀ (F.run hy) F.D ht :=
    ⟨hrob,(F.spec hy).1,hver,(F.spec hy).2.1,hx,hy,F.pos,hheight⟩
  have hj := transition s S f h C initialKeys initialAction initialBands initialHeights p m r
    F₀ (F.run hy) s B F.D hk hu ht₀ hc hm (fun b => b.elim) hh ha hr gap hgap
  have hm₀ : Track.archive (tracks s S f h (initialKeys (ι:=ι))
      initialAction initialBands initialHeights) = 0 := by simp [Track.archive]
  have hc₀ : capacity S initialKeys initialBands initialHeights = 0 := by simp [capacity]
  rw [hm₀,hc₀] at hj
  simp only [Track.surcharge,Finset.univ_eq_empty,Finset.sum_empty,map_zero,zero_div,
    mul_zero,add_zero] at hj
  exact hj

set_option maxHeartbeats 1800000 in
omit [Fintype R] in
theorem launch_chain [Profiles] [Nonempty Q] [NeZero n]
    (F₀ : Fleet A (before f p) e H weight I d T J univ)
    (hrob : Robust F₀.work) (hver : Verified F₀ F.D)
    (B : WindowPrice.System K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hheight : ∀ q, ht ≤ levelTop (H q) d)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, (r j).m = 0 ∨ ¬ v.resPrime.val ∣ (r j).m) (hr : ∀ j, (r j).t ≤ ht)
    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ Real.log v.resPrime.val + gap j i)
    (u : ℕ → Page K Q n J) (fee : ℕ → ℝ) (N : ℕ)
    (h₀ : u 0 = now S (enlarge s f) (typed s S f h)
      (index s C initialKeys) (action s C initialAction)
      (intervals s C initialBands) (heights s C initialHeights) p F hs)
    (hnext : ∀ i < N, Route B r (u i) (u (i+1)) (fee i)) :
    Route B r (page F₀ 0 0) (u N)
      (F₀.work.err + (∑ j, ∑ i, (S j).mass*t*gap j i) + ∑ i ∈ range N, fee i) := by
  have hj := launch s S f h C p m r F hs F₀ hrob hver B hk hu ht₀ hheight hm hh ha hr gap hgap
  have hu' := Route.chain u fee N hnext
  rw [h₀] at hu'
  exact Route.join ⟨_,hj,le_rfl⟩ hu'

end Alphabet
end
end Erdos137.Scalar.Frame.Cold.Prior
#print axioms Erdos137.Scalar.Frame.Cold.Prior.Alphabet.launch_chain
