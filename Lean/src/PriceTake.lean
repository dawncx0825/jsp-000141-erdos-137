import PriceEmit
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField ProbeCalculus.BProbe Real FlagOverlap Finset
open WindowPrice Profile Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] {v : FinPlace E} {κ : ℝ}
  {L : ScaledModel v κ} {W : World L.series} {c : Cut}
  {P : Prism v.resPrime E} {b : Budget v.resPrime} {T : Jets.Frame L.series P b}
  {β γ α : Type} [Fintype β] [Fintype γ] [Fintype α] {m s : ℕ} [NeZero m] [NeZero s]
  {H d : ℝ}

theorem take_common (hd : 0 ≤ d) (hH : 0 ≤ H) (hs : s ∣ m)
    (C : α → β → 𝓞 E) (δ : α → ℝ) (hδ : ∀ j, 0 ≤ δ j)
    {x z : β → W.Val (fun _ => 𝓞 E)}
    (hx : ∀ j, W.HasTapMod c d 0 (x j)) (hz : ∀ j, W.HasTapMod c d 0 (z j))
    (hpx : ∀ j, W.HasTapMod c (d+H) s (x j)) (hpz : ∀ j, W.HasTapMod c (d+H) s (z j))
    (hy : ∀ j, W.HasTapMod c (d+δ j) 0 (fun i w => ∑ k, C j k * (x k i w + z k i w)))
    (Q M : Tuple L.series c.J β E m) (hQ : Q ≤ front H hs ⊔ tapRows c.J m univ C δ)
    (hM : Q ≤ front H hs ⊔ M) (h : Gets W c d M (reduceTuple m W x)) :
    Gets W c d Q (reduceTuple m W z) := by
  have h₀ := (gets_front hs hd hH hx).mpr hpx
  have h₁ := (gets_front hs hd hH (x:=x+z) (fun i => (hx i).add (hz i))).mpr
    (fun i => (hpx i).add (hpz i))
  have h₂ := get_rows hd C δ hδ (x:=x+z) (fun i => (hx i).add (hz i)) hy m
  have hx' := (gets_sup.mpr ⟨h₀,h⟩).mono hM
  have hy' := (gets_sup.mpr ⟨h₁,h₂⟩).mono hQ
  have he : reduceTuple m W (x+z) - reduceTuple m W x = reduceTuple m W z := by
    funext i w j
    simp only [reduceTuple,Pi.sub_apply,Pi.add_apply,map_add,add_sub_cancel_left]
  rw [← he]
  exact World.Has.sub hy' hx'

variable [Profiles] [IsGalois ℚ E] {r : ℕ} {B : Type} [Fintype B]
  {D : B → Band} {X : ℝ} {t : B → ℝ}

theorem take_all (h : Ready T) (hd : 0 ≤ d) (hH : 0 ≤ H)
    (hB : ∀ i, (D i).hi * (d+H) ≤ b.energy) (hr : r ≤ b.shifts)
    (V : α → Actual E) (a : α → γ)
    {x : γ ⊕ β → W.Val (fun _ => 𝓞 E)} (hx : ∀ i, W.HasTapMod c d 0 (x i))
    (hj : ∀ l i j, 2*marks v r X (t l) (V i) j ≤ b.n)
    (he : ∀ l i j, 0 < marks v r X (t l) (V i) j → ∃ A : Band,
      Emits L W j.2⁻¹ c.J A (marks v r X (t l) (V i) j) (d+H) (x (.inl (a i))) ∧
      ∀ y ∈ D l, freq v κ j.1.val * y ∈ A) :
    Gets W c d ((univ.sup (fun i => actualRegister v T c.J V r X (t i)
      (sources v (b:=b) a β) (D i) H)).pull (lower (dvd_mul_left (v.resPrime.val^b.n) s)))
      (reduceTuple (s*v.resPrime.val^b.n) W x) := by
  rw [gets_lower hd hx]
  exact gets_all (basal hx _) fun i _ => get_register h hd hH (hB i) hr V a hx (hj i) (he i)
end
end Erdos137.Price
#print axioms Erdos137.Price.take_common
#print axioms Erdos137.Price.take_all
