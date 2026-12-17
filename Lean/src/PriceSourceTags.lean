import PriceAnchors
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {v : FinPlace E}
  {κ : ℝ} {L : ScaledModel v κ} {X : ℝ} {M Z G : ℕ} [NeZero M] {ζ : E}
  {hζ : IsPrimitiveRoot ζ M} {α γ : Type} [Fintype α] {m : α → ℕ} {k n r : ℕ}
  {V U : Whole m k → Actual E} {fee : Whole m k → ℝ}
  {D : ∀ i, LeafData hζ X Z G (V i) (fee i)} (A : Arrangement hζ V U fee D)
  {J Y : Type} [Finite Y] [Nonempty Y] {B : Env Y} {T : Test E B}
  (C : J → Cut) (x : J → Y → γ ⊕ Coordinates n (Whole m k) → 𝓞 E)
  (a : Whole m k → γ) {H : ℝ}

theorem tagged_of_orders (hk : 0 < κ)
    (p : Mesh v.resPrime.val)
    (hp : ∀ u ∈ anchors A.m r v.resPrime.val, 1 ≤ u → u < v.resPrime.val → u ∈ p.s)
    {t : ↥p.s → ℝ} (ht : ∀ i, t i ∈ Set.Ioo (1/(p.band i).hi) (1/(p.band i).lo))
    (h : ∀ W : World L.series, ∀ y, W.Sees (T.read L) y →
      ∀ u i g e, 0 < A.orders i g e →
        Emits L W g⁻¹ (C u).J ((A.m.band e).scale κ hk) (A.orders i g e) H
          (fun n w => x u (y n w) (.inl (a i)))) :
    Tagged v V r X p.band t a C x H T L := by
  intro W y hy u l i j hj
  let b := (v.resPrime.val:ℝ)^j.1.val/t l
  have hb : b < X := by
    by_contra hn
    change 0 < ⌊observe X (V i) j.2 b⌋₊ at hj
    simp [observe,hn] at hj
  obtain ⟨e,he,he'⟩ := subordinate A.m r p (prime_gt v.resPrime).le hp l j.1 (ht l) hb
  have eq : marks v r X (t l) (V i) j = A.orders i j.2 e := by
    change ⌊observe X (V i) j.2 b⌋₊ = _
    rw [observe,ite_eq_left hb,← A.orders_spec i j.2 e he,Nat.floor_natCast]
  rw [eq] at hj ⊢
  refine ⟨(A.m.band e).scale κ hk,h W y hy u i j.2 e hj,fun z hz => ?_⟩
  rw [freq,mul_assoc,Band.mul_mem_scale]
  exact he' z hz
end
end Erdos137.Price
#print axioms Erdos137.Price.tagged_of_orders
