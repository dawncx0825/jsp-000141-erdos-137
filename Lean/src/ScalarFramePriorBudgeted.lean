import ScalarFramePriorArch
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

set_option maxHeartbeats 1100000 in
omit [Fintype R] in
theorem budgeted [Profiles] [Nonempty Q] [NeZero n]
    (B : WindowPrice.System K)
    (hk : 0 < κ) (hu : v.abv (discr K) = 1) (ht₀ : 0 ≤ t)
    (hheight : ∀ q, ht ≤ levelTop (H q) d)
    (hm : ∀ q l i, m l = (s (p q l i)).factor)
    (hl : ∀ b, top b ≤ t)
    (hh : ∀ l ∈ T, ∀ k, weight l = 1/(2:ℝ)^k → ∀ i, levelTop (H i) k ≤ t)
    (ha : ∀ j, (r j).m = 0 ∨ ¬ v.resPrime.val ∣ (r j).m) (hr : ∀ j, (r j).t ≤ ht)
    (gap : (j : ι) → ix j → ℝ)
    (hgap : ∀ j i, ∑ b, (C.B j i b).len ≤ Real.log v.resPrime.val + gap j i)
    {M : ℝ} (hM : 0 < M) (hband : ∀ b, M ≤ (bands b).lo)
    (D₀ : Band) (hd : ∀ b, D₀.len ≤ (bands b).len)
    {W : ℝ} (hw : 0 ≤ W) (hb : ∀ i (σ : K →+* ℂ) (y : X), ‖σ (f (j i) y)‖ ≤ exp W) :
    Route B r (now S f h j g bands top p F hs)
      (now S (enlarge s f) (typed s S f h) (index s C j) (action s C g) (intervals s C bands)
        (heights s C top) p F hs)
      (F.allowance (before f p) +
        (∑ b, (S (j b)).mass) * (κ * Real.log v.resPrime.val / M) +
        κ * (((∑ i, (S (j i)).mass) *
          (1/M * (|WindowPrice.psi (D₀.lo / D₀.hi)| + W + log 2 / 2))) / v.place.weight) +
        ∑ j, ∑ i, (S j).mass*t*gap j i) := by
  refine (evolve s S f h C j g bands top p m r F hs B hk hu ht₀
    hheight hm hl hh ha hr gap hgap hM hband).mono ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (archive_le s S f h j g bands top D₀ hd hM hband hw hb)
      v.place.weight_pos.le) hk.le)) le_rfl
end Alphabet

end
end Erdos137.Scalar.Frame.Cold.Prior
