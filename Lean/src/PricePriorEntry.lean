import PricePriorBound
namespace Erdos137.Price
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open ProbeCalculus Cone Filter NumberField Finset WindowPrice Profile Erdos137.Up Real
open Erdos137.Scalar Erdos137.Scalar.Frame Erdos137.Scalar.Frame.Cold
open scoped Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {v : FinPlace E}
  {X : ℝ} {M Z G : ℕ} [NeZero M] {ζ : E} {hζ : IsPrimitiveRoot ζ M}
  {α : Type} [Fintype α] {V U : α → Actual E} {fee : α → ℝ}
  {D : ∀ i, LeafData hζ X Z G (V i) (fee i)} (A : Arrangement hζ V U fee D)
  {P : Prism v.resPrime E}
attribute [local instance] Erdos137.Relative.Joint.allProfiles

set_option maxHeartbeats 1500000 in
theorem prior_entry (hP : P.Lifts) (i : α)
    (hc : ∀ g y, 0 < y → (cutVal X g y (V i) : ℝ) = observe X (V i) g y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k N : ℕ), [NeZero N] → v.resPrime.val^k ∣ N →
    ∀ (t : ℝ), C*(1+k*log v.resPrime.val) ≤ t →
    ∀ {κ : ℝ} (hk : 0 < κ) {Y : Type} [Finite Y] [Nonempty Y] {B : Env Y}
      {I : Sector} {x : Y → 𝓞 E} (hx : B.Typed I x) (T : Test E B),
    (∀ L : ScaledModel v κ, ∀ W : World L.series, ∀ y, W.Sees (T.read L) y →
      ∀ g e, 0 < A.orders i g e →
        Emits L W g⁻¹ I ((A.m.band e).scale κ hk) (A.orders i g e) t
          (fun n w => x (y n w))) →
    WarmUB v κ (T + typedPrefix hx t N) T
      (I.mass * (t * log (Nat.card (ModO E N)) - (packet hζ 1 X (V i)).R * (k * log v.resPrime.val))) := by
  let r := Nat.log v.resPrime.val ⌊X⌋₊
  obtain ⟨p,τ,hp,ht⟩ := prior_partition v A.m r
  obtain ⟨C,hC,h⟩ := prior_high v p r (V i) τ P
  refine ⟨C,hC,?_⟩
  intro k N _ hN t h₀ κ hk Y _ _ B I x hx T hy
  have ht' : 0 ≤ t := (mul_nonneg hC (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast v.resPrime.prop.one_lt.le))))).trans h₀
  let W₀ : Band := ⟨1,v.resPrime.val,one_pos,prime_gt _⟩
  let m := fun l => marks v r X (τ l) (V i)
  have hd : (↑(univ : Finset ↥p.s) : Set ↥p.s).Pairwise fun j l =>
      Disjoint (↑(p.band j) : Set ℝ) (p.band l) := by
    intro j _ l _ hne
    refine Set.disjoint_left.mpr fun y hj hl => ?_
    rcases p.separation hne with h|h
    · exact hj.2.not_ge (h.trans hl.1)
    exact hl.2.not_ge (h.trans hj.1)
  have hm : (∑ l, (p.band l).width *
      prefixRate v.resPrime (activeSet (m l)) (realSlot v) (m l) k) =
      (packet hζ 1 X (V i)).R * (k * log v.resPrime.val) := by
    change _ = galRank 1 X (V i) * _
    simp only [m,prefix_marked,← mul_assoc,← sum_mul]
    rw [mesh_rank v A.m p hp (V i) (A.entry i) τ ht hc le_rfl]
  rw [← hm]
  refine prior_multi hx hP hk W₀ (by change _ ≤ _ * (1:ℝ);rw [mul_one]) p.band m
    (fun l _ => Band.le_iff.mpr ⟨p.ge _ l.property,p.top _ l.property⟩) hd ht' hN
    (fun l _ => h k t h₀ l) T ?_
  intro L W y hY l _ j hj
  let b := (v.resPrime.val:ℝ)^j.1.val/τ l
  have hb : b < X := by
    by_contra hn
    change 0 < ⌊observe X (V i) j.2 b⌋₊ at hj
    simp [observe,hn] at hj
  obtain ⟨e,he,he'⟩ := subordinate A.m r p (prime_gt v.resPrime).le hp l j.1 (ht l) hb
  have eq : m l j = A.orders i j.2 e := by
    change ⌊observe X (V i) j.2 b⌋₊ = _
    rw [observe,ite_eq_left hb,← A.orders_spec i j.2 e he,Nat.floor_natCast]
  rw [eq] at hj ⊢
  refine ⟨(A.m.band e).scale κ hk,hy L W y hY j.2 e hj,fun z hz => ?_⟩
  rw [freq,mul_assoc,Band.mul_mem_scale]
  exact he' z hz
end
end Erdos137.Price
#print axioms Erdos137.Price.prior_entry
